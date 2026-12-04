import S8S10.TotalProducerHistory
import S8S10.ProducerEventDiamond
import S8S10.CoreObservation
import S8S10.FixedReference

namespace S8S10.PortOrigin.TotalProducerPolicy

open TotalProducerHistory (Seed Tree extract)
open ProducerEventDiamond (Event Edge Formed)
open Schedule (Trace Steps Terminal MaximalRun)

abbrev Record (α : Type) := Option (Tree α)
abbrev Policy (α : Type) := Record α → Record α → Bool
abbrev Node (α : Type) := Cell (Record α) Empty

def oracle (g : Net Tag) (base : Seed α) (choose : Policy α) : Oracle := fun r i j =>
  choose (extract base g r.past i .dupPos) (extract base g r.past j .dupNeg)

def decorate (g : Net Tag) (lab : Nat → Tag → Record α) : Net (Node α) :=
  ⟨g.nodes.map (fun (i,a) => (i,.core a (lab i a))),g.wires⟩

def decode (g : Net Tag) (base : Seed α) (r : RefState) := decorate r.net (extract base g r.past)

theorem decorate_wf (g : Net Tag) (lab : Nat → Tag → Record α) (bd : List Polarity) :
    (decorate g lab).wellFormedB (cellSignature _ Empty) bd = g.wellFormedB nativeSignature bd := by
  have ports : (decorate g lab).portList (cellSignature _ Empty) bd = g.portList nativeSignature bd := by
    simp [Net.portList,decorate,List.flatMap_map,cellSignature,nativeSignature]
  simp only [Net.wellFormedB,Net.polarized,ports]
  simp [decorate,List.map_map,Function.comp_def]

private def newTree (action : Action) (p n : Record α) (slot : Nat) : Option (Tree α) := do
  return .output action slot (← p) (← n)

private def bit (choose : Policy α) (a b : Tag) (p n : Record α) :=
  if a = .dupPos ∧ b = .dupNeg then choose p n else false

private def rule (choose : Policy α) : Node α → Node α → Option (Patch (Record α) Empty)
  | .core a p,.core b n => do
    let d := bit choose a b p n
    let rhs ← nativeRhs d a b
    let action := actionOf a b d
    return ⟨decorate rhs (fun slot _ => newTree action p n slot),some action⟩
  | .manager _ m,_ => nomatch m
  | _,.manager _ m => nomatch m

/-- A mathematical machine carrying both ordered parent trees on every
    output node. There is no bound here on the size of a tree label. -/
def machine (choose : Policy α) : Machine (Record α) Empty where
  rule := rule choose
  typed := by
    rintro (⟨a,p⟩ | ⟨_,m⟩) (⟨b,n⟩ | ⟨_,m⟩) patch selected <;> try exact nomatch m
    obtain ⟨rhs,found,eq⟩ := Option.bind_eq_some_iff.mp selected
    cases eq
    change (decorate rhs _).wellFormedB _ (rhsBoundary nativeSignature a b) = true
    rw [decorate_wf]
    exact nativeRhs_valid _ _ _ _ found

private theorem resident : (i,Cell.core a lab) ∈ (decorate g labs).nodes ↔
    (i,a) ∈ g.nodes ∧ lab = labs i a := by
  constructor
  · intro mem
    obtain ⟨⟨_,_⟩,live,eq⟩ := List.mem_map.mp mem
    cases eq; exact ⟨live,rfl⟩
  · rintro ⟨mem,rfl⟩
    exact List.mem_map.mpr ⟨_,mem,rfl⟩

private theorem alloc (g : Net Tag) (lab : Nat → Tag → Record α) : (decorate g lab).nextId = g.nextId := by
  obtain ⟨ns,ws⟩ := g
  induction ns with
  | nil => rfl
  | cons h _ ih => exact congrArg (max (h.1+1)) ih

private theorem decorate_contract (g rhs : Net Tag) (before after_ born : Nat → Tag → Record α)
    (i j : Nat) (a b : Tag)
    (kept : ∀ id tag, (id,tag) ∈ g.nodes → id ≠ i → id ≠ j → after_ id tag = before id tag)
    (added : ∀ slot tag, (slot,tag) ∈ rhs.nodes → after_ (g.nextId+slot) tag = born slot tag) :
    decorate (contract nativeSignature g i j a b rhs) after_ =
      contract (cellSignature (Record α) Empty) (decorate g before) i j (.core a (before i a)) (.core b (before j b))
        (decorate rhs born) := by
  apply Net.mk.injEq .. |>.mpr
  constructor
  · simp only [contract,alloc]
    simp only [decorate,List.map_append,List.map_map,List.filter_map]
    congr 1
    · apply List.map_congr_left
      rintro ⟨id,tag⟩ mem
      obtain ⟨live,away⟩ := List.mem_filter.mp mem
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp away
      exact congrArg (fun lab => (id,Cell.core tag lab)) (kept id tag live (bne_iff_ne.mp l) (bne_iff_ne.mp r))
    · apply List.map_congr_left
      rintro ⟨slot,tag⟩ mem
      exact congrArg (fun lab => (g.nextId+slot,Cell.core tag lab)) (added slot tag mem)
  · simp only [contract,alloc]; rfl

private theorem patch_lookup (rule : nativeRhs d a b = some k) (mem : (slot,tag) ∈ k.nodes) :
    k.nodes.lookup slot = some tag := by
  have all : (nativeRhs d a b).all (fun h => h.nodes.all fun v => h.nodes.lookup v.1 == some v.2) = true := by
    cases d <;> cases a <;> cases b <;> decide +kernel
  rw [rule] at all
  exact beq_iff_eq.mp (List.all_eq_true.mp all _ mem)

theorem successor (g : Net Tag) (base : Seed α)
    (found : nativeRhs (o r i j) a b = some k) :
    let f := frameOf o r i j a b
    let lab := extract base g r.past
    decode g base ⟨contract nativeSignature r.net i j a b k,f :: r.past⟩ =
      contract (cellSignature (Record α) Empty) (decode g base r) i j (.core a (lab i a)) (.core b (lab j b))
        (decorate k (fun slot _ => newTree f.action (lab i a) (lab j b) slot)) := by
  intro f lab
  apply decorate_contract
  · intro id tag node p n
    have lo := Net.lt_nextId_of_mem node
    simp [extract,f,frameOf,lo,p,n,guard]
  · intro slot tag mem
    have hi : ¬r.net.nextId + slot < f.before.nextId := by change ¬_ < r.net.nextId; omega
    have patch : TotalProducerHistory.rhs f.action = some k := (Lineage.actual_patch a b (o r i j)).trans found
    simp only [extract,if_neg hi,patch]
    change (do
      guard (k.nodes.lookup (r.net.nextId+slot-r.net.nextId) == some tag)
      return Tree.output f.action (r.net.nextId+slot-r.net.nextId) (← lab i a) (← lab j b)) = _
    simp [newTree,patch_lookup found mem,guard]

def event (g : Net Tag) (base : Seed α) (past : List Frame) (f : Frame) : Event (Record α) Empty :=
  ⟨.core f.action.positive (extract base g past f.positiveId f.action.positive),
   .core f.action.negative (extract base g past f.negativeId f.action.negative),⟨some f.action,0⟩⟩

/-- Project one raw native edge, with the literal records at its principals. -/
theorem step (fire : RefFire (oracle g base choose) r f u) :
    Edge (machine choose) (graphOf (decode g base r)) (event g base r.past f) (graphOf (decode g base u)) := by
  cases fire with
  | @fire i j a b k live found =>
    let o := oracle g base choose
    let f := frameOf o r i j a b
    let lab := extract base g r.past
    let d := bit choose a b (lab i a) (lab j b)
    have norm : d = (actionOf a b (o r i j)).pairing.getD false := by
      by_cases both : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := both; rfl
      · simp [d,bit,actionOf,both]
    have patch : nativeRhs d a b = some k := (norm ▸ Lineage.actual_patch a b (o r i j)).trans found
    have action : actionOf a b d = f.action := by
      rw [norm]; by_cases both : a = .dupPos ∧ b = .dupNeg <;> simp [f,frameOf,actionOf,both]
    let out : Patch (Record _) Empty := ⟨decorate k (fun slot _ => newTree f.action (lab i a) (lab j b) slot),some f.action⟩
    have hit : (machine choose).rule (.core a (lab i a)) (.core b (lab j b)) = some out := by
      change rule choose (.core a (lab i a)) (.core b (lab j b)) = some out
      simp [rule,show nativeRhs (bit choose a b (lab i a) (lab j b)) a b = some k from patch,
        show actionOf a b (bit choose a b (lab i a) (lab j b)) = f.action from action,out]
    have active : ActiveAt (cellSignature _ Empty) (decode g base r) i j (.core a (lab i a)) (.core b (lab j b)) :=
      ⟨live.1,resident.mpr ⟨live.2.1,rfl⟩,resident.mpr ⟨live.2.2.1,rfl⟩,live.2.2.2⟩
    rw [successor g base found]
    simpa only [event,out,noManagers] using Edge.fire active hit

def events (g : Net Tag) (base : Seed α) : List Frame → List Frame → List (Event (Record α) Empty)
  | _,[] => []
  | past,f::fs => event g base past f :: events g base (f::past) fs

theorem detailed (path : Trace (RefFire (oracle g base choose)) fs r u) :
    Trace (Edge (machine choose)) (events g base r.past fs) (graphOf (decode g base r)) (graphOf (decode g base u)) := by
  induction path with
  | nil => exact .nil
  | @cons r f v fs u edge _ ih =>
    have past : v.past = f :: r.past := by cases edge; rfl
    simp only [events,← past]
    exact .cons (step edge) ih

private theorem formed (g : Net Tag) (base : Seed α) (wf : r.net.WellFormed nativeSignature bd) :
    Formed bd (graphOf (decode g base r)) := by
  refine ⟨_,rfl,?_⟩
  change (decorate _ _).wellFormedB _ _ = true
  rwa [decorate_wf]

private theorem stopped (wf : r.net.WellFormed nativeSignature bd) (halt : Terminal (RefStep (oracle g base choose)) r) :
    Terminal (PhysStep (machine choose)) (graphOf (decode g base r)) := by
  rintro h ⟨c,edge⟩
  have good : (decode g base r).WellFormed (cellSignature _ Empty) bd := by
    change (decorate _ _).wellFormedB _ _ = true
    rwa [decorate_wf]
  obtain ⟨_,raw,_⟩ := RepresentativeLift.lift_step (.of_wellFormed good) edge
  cases raw with
  | @fire i j p n patch active hit =>
    cases p with
    | manager _ m => exact nomatch m
    | core a p =>
      cases n with
      | manager _ m => exact nomatch m
      | core b n =>
        exact (ref_terminal_iff _ _).mp halt i j a b
          ⟨active.1,(resident.mp active.2.1).1,(resident.mp active.2.2.1).1,active.2.2.2⟩

theorem erase (g : Net Tag) (base : Seed α) (r : RefState) :
    Graph.mapLabels Cell.coreTag (graphOf (decode g base r)) = graphOf r.net := by
  change graphOf ((decode g base r).mapLabels Cell.coreTag) = _
  cases r with | mk net past =>
    cases net
    simp [decode,decorate,Net.mapLabels,List.map_map,Function.comp_def,Cell.coreTag,graphOf]

theorem length_events (g : Net Tag) (base : Seed α) (past fs : List Frame) :
    (events g base past fs).length = fs.length := by
  induction fs generalizing past with
  | nil => rfl
  | cons f fs ih => simp [events,ih]

theorem completed_events (wf : r.net.WellFormed nativeSignature bd)
    (left : Trace (RefFire (oracle g base choose)) fs r u) (right : Trace (RefFire (oracle g base choose)) hs r v)
    (uStop : Terminal (RefStep (oracle g base choose)) u) (vStop : Terminal (RefStep (oracle g base choose)) v) :
    graphOf (decode g base u) = graphOf (decode g base v) ∧ (events g base r.past fs).Perm (events g base r.past hs) :=
  ProducerEventDiamond.machine_completed (formed g base wf) (detailed left) (detailed right)
    (stopped (reference_wellFormed left.steps wf) uStop) (stopped (reference_wellFormed right.steps wf) vStop)

/-- A terminating witness bounds every finite prefix for this two-producer policy. -/
theorem prefix_bound (wf : r.net.WellFormed nativeSignature bd)
    (full : Trace (RefFire (oracle g base choose)) fs r z)
    (halt : Terminal (RefStep (oracle g base choose)) z)
    (pre : Steps (RefStep (oracle g base choose)) k r u) : k ≤ fs.length := by
  obtain ⟨ps,other,rfl⟩ := pre.labels
  obtain ⟨rest,_,perm⟩ := ProducerEventDiamond.machine_prefix (formed g base wf) (detailed full)
    (stopped (reference_wellFormed full.steps wf) halt) (detailed other)
  have length := perm.length_eq
  simp only [length_events,List.length_append] at length
  omega

/-- Every maximal native schedule reaches the same decorated and bare whole
    graphs at the same step count if any schedule reaches a whole-net halt.
    The argument also applies when the seed is partial. -/
theorem all_schedules (wf : r.net.WellFormed nativeSignature bd) (path : Steps (RefStep (oracle g base choose)) k r z)
    (halt : Terminal (RefStep (oracle g base choose)) z) (run : MaximalRun (RefStep (oracle g base choose)) r out) :
    ∃ u, out = some (k,u) ∧ graphOf (decode g base u) = graphOf (decode g base z) ∧ graphOf u.net = graphOf z.net := by
  obtain ⟨fs,tr,rfl⟩ := path.labels
  cases run with
  | finite pre otherStop =>
    obtain ⟨ps,other,rfl⟩ := pre.labels
    obtain ⟨eq,perm⟩ := completed_events wf other tr otherStop halt
    have len := perm.length_eq
    simp only [length_events] at len
    exact ⟨_,by rw [len],eq,by simpa only [erase] using congrArg (Graph.mapLabels Cell.coreTag) eq⟩
  | infinite inf =>
    obtain ⟨u,pre⟩ := inf.prefixOfLength (fs.length+1)
    have bound := prefix_bound wf tr halt pre
    omega

private theorem events_append (g : Net Tag) (base : Seed α) (past left right : List Frame) :
    events g base past (left ++ right) =
      events g base past left ++ events g base (left.reverse ++ past) right := by
  induction left generalizing past with
  | nil => rfl
  | cons f fs ih => simp [events,ih,List.append_assoc]

/-- Test all waiting interactions on all schedules against one terminating
    trace. This includes exposed pairs that the competing prefix has not fired.
    The evidence retains both full input records, the tags and the chosen action. -/
theorem active_mem (wf : r.net.WellFormed nativeSignature bd) (full : Trace (RefFire (oracle g base choose)) fs r z)
    (halt : Terminal (RefStep (oracle g base choose)) z) (pre : Steps (RefStep (oracle g base choose)) k r s)
    (live : ActiveAt nativeSignature s.net i j a b) :
    event g base s.past (frameOf (oracle g base choose) s i j a b) ∈ events g base r.past fs := by
  let o := oracle g base choose
  let f := frameOf o s i j a b
  obtain ⟨ps,path,_⟩ := pre.labels
  obtain ⟨rhs,chosen⟩ := Option.isSome_iff_exists.mp (nativeRhs_total a b live.2.2.2.1 live.2.2.2.2.1 (o s i j))
  let next : RefState := ⟨contract nativeSignature s.net i j a b rhs,f::s.past⟩
  have edge : RefFire o s f next := .fire live chosen
  have extended := path.append (Trace.cons edge .nil)
  obtain ⟨_,_,perm⟩ := ProducerEventDiamond.machine_prefix (formed g base wf) (detailed full)
    (stopped (reference_wellFormed full.steps wf) halt) (detailed extended)
  apply perm.mem_iff.mpr (List.mem_append_left _ ?_)
  rw [events_append,← FixedReference.past_of_trace path]
  exact List.mem_append_right _ List.mem_cons_self

/-- Lift an ordinary choice on two trees to the partial-seed interface.
    The default is never consulted at any reachable fan of a total seed. -/
def ofTotal (choose : Tree α → Tree α → Bool) (fallback := false) : Policy α
  | some x,some y => choose x y
  | _,_ => fallback

theorem actual_choice {base : Seed α} (seed : TotalProducerHistory.Total g base) (choose : Tree α → Tree α → Bool) (fallback : Bool)
    (pre : Steps (RefStep prior) k ⟨g,[]⟩ r) (live : ActiveAt nativeSignature r.net i j .dupPos .dupNeg) :
    ∃ x y, extract base g r.past i .dupPos = some x ∧ extract base g r.past j .dupNeg = some y ∧
      oracle g base (ofTotal choose fallback) r i j = choose x y := by
  obtain ⟨x,hx⟩ := TotalProducerHistory.total seed pre live.2.1
  obtain ⟨y,hy⟩ := TotalProducerHistory.total seed pre live.2.2.1
  exact ⟨x,y,hx,hy,by simp [oracle,hx,hy,ofTotal]⟩

/-- Locate a detailed event in the original concrete execution. -/
theorem event_in_trace (run : Trace (RefFire o) fs r z) (mem : e ∈ events g base r.past fs) :
    ∃ front f tail s u, fs = front ++ f :: tail ∧ Trace (RefFire o) front r s ∧ RefFire o s f u ∧
      Trace (RefFire o) tail u z ∧ event g base s.past f = e := by
  induction run with
  | nil => cases mem
  | @cons r f s fs z edge rest ih =>
    have past : s.past = f::r.past := by cases edge; rfl
    rcases List.mem_cons.mp mem with eq | later
    · exact ⟨[],f,fs,r,s,rfl,.nil,edge,rest,eq.symm⟩
    · obtain ⟨front,k,tail,v,u,split,pre,fire,post,hit⟩ := ih (past.symm ▸ later)
      exact ⟨f::front,k,tail,v,u,by simp [split],.cons edge pre,fire,post,hit⟩

/-- Both records at any exposed fan on any alternative prefix are present
    at one actual fan firing of the specified terminating reference run. -/
theorem fan_in_trace (wf : r.net.WellFormed nativeSignature bd)
    (full : Trace (RefFire (oracle g base choose)) fs r z) (halt : Terminal (RefStep (oracle g base choose)) z)
    (pre : Steps (RefStep (oracle g base choose)) k r s) (live : ActiveAt nativeSignature s.net i j .dupPos .dupNeg) :
    ∃ front f tail v u, fs = front ++ f :: tail ∧ Trace (RefFire (oracle g base choose)) front r v ∧
      RefFire (oracle g base choose) v f u ∧ Trace (RefFire (oracle g base choose)) tail u z ∧
      f.action = actionOf .dupPos .dupNeg (oracle g base choose s i j) ∧
      extract base g v.past f.positiveId .dupPos = extract base g s.past i .dupPos ∧
      extract base g v.past f.negativeId .dupNeg = extract base g s.past j .dupNeg := by
  obtain ⟨front,f,tail,v,u,split,path,edge,post,ev⟩ := event_in_trace full (active_mem wf full halt pre live)
  have act := Option.some.inj (congrArg (fun e => e.charge.commit) ev)
  change f.action = actionOf .dupPos .dupNeg (oracle g base choose s i j) at act
  have positive := congrArg Event.pos ev
  have negative := congrArg Event.neg ev
  simp only [event,frameOf,act,actionOf,Cell.core.injEq,true_and] at positive negative
  exact ⟨front,f,tail,v,u,split,path,edge,post,act,positive,negative⟩

end S8S10.PortOrigin.TotalProducerPolicy
