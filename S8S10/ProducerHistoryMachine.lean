import S8S10.SocketCausality
import S8S10.FrontCopyFanRefinement

namespace S8S10.PortOrigin.ProducerHistoryMachine

open SocketCausality (Tree atNode)
open FrontCopyFanHistory (compareRequests)
open FrontCopyReplay (records)
open Schedule (Steps Trace Terminal)

abbrev Record := GroupedRequestMachine.Record × Option Tree
abbrev Node := Cell Record Empty

def decorate (g : Net Tag) (labels : Nat → Tag → Record) : Net Node :=
  ⟨g.nodes.map (fun (i,a) => (i,.core a (labels i a))),g.wires⟩

theorem decorate_wf (g : Net Tag) (labels : Nat → Tag → Record) (bd : List Polarity) :
    (decorate g labels).wellFormedB (cellSignature Record Empty) bd = g.wellFormedB nativeSignature bd := by
  have ports : (decorate g labels).portList (cellSignature Record Empty) bd = g.portList nativeSignature bd := by
    simp [Net.portList,decorate,List.flatMap_map,cellSignature,nativeSignature]
  simp only [Net.wellFormedB,Net.polarized,ports]
  simp [decorate,List.map_map,Function.comp_def]

def parents (action : Action) (slot : Nat) (positive negative : Option Tree) : Option Tree := do
  return .output action slot (← positive) (← negative)

def newborn (a b : Tag) (p n : Record) (rhs : Net Tag) (action : Action) (slot : Nat) : Record :=
  (FrontCopyMachine.newborn a b p.1 n.1 rhs slot,parents action slot p.2 n.2)

def rule : Node → Node → Option (Patch Record Empty)
  | .core a p,.core b n => do
    let d ← GroupedRequestOrigins.decision a b p.1 n.1
    let rhs ← nativeRhs d a b
    let action := actionOf a b d
    return ⟨decorate rhs (fun slot _ => newborn a b p n rhs action slot),some action⟩
  | .manager _ m,_ => nomatch m
  | _,.manager _ m => nomatch m

def machine : Machine Record Empty where
  rule := rule
  typed := by
    rintro (⟨a,p⟩ | ⟨_,m⟩) (⟨b,n⟩ | ⟨_,m⟩) patch hit <;> try exact nomatch m
    obtain ⟨d,_,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨rhs,found,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    change (decorate rhs _).wellFormedB _ (rhsBoundary nativeSignature a b) = true
    rw [decorate_wf]
    exact nativeRhs_valid _ _ _ _ found

def labels (r : RefState) (id : Nat) (tag : Tag) : Record := (records r id tag,atNode r id tag)
def decode (r : RefState) := decorate r.net (labels r)

/-- Initial producer names are obtained once from the compiled source.
    An unnamed seed and each of its descendants carry no producer tree. -/
def implementation : Implementation Record Empty where
  toMachine := machine
  initial A t := decode (refInit A t)
  decoration _ _ _ := .core _
  initialWF A t closed := by
    change (decorate (compileRoot A t) _).wellFormedB _ _ = true
    rw [decorate_wf]
    exact compileRoot_wellFormed A t closed

def forgetNode : Node → GroupedRequestMachine.Node
  | .core a p => .core a p.1
  | .manager _ m => nomatch m

theorem forget_decorate (g : Net Tag) (rec : Nat → Tag → Record) :
    (decorate g rec).mapLabels forgetNode = GroupedRequestMachine.decorate g (fun i a => (rec i a).1) := by
  simp [decorate,Net.mapLabels,GroupedRequestMachine.decorate,List.map_map,Function.comp_def,forgetNode]

theorem forget_decode (r : RefState) : (decode r).mapLabels forgetNode = FrontCopyReplay.decode r :=
  forget_decorate ..

theorem forget_rule (p n : Node) :
    (rule p n).map (fun k => (⟨k.rhs.mapLabels forgetNode,k.commit⟩ : Patch GroupedRequestMachine.Record Empty)) =
      FrontCopyMachine.rule (forgetNode p) (forgetNode n) := by
  cases p with
  | manager _ m => exact nomatch m
  | core a p =>
    cases n with
    | manager _ m => exact nomatch m
    | core b n =>
      cases hd : GroupedRequestOrigins.decision a b p.1 n.1 with
      | none => simp [rule,FrontCopyMachine.rule,forgetNode,hd]
      | some d =>
        cases h : nativeRhs d a b <;> simp [rule,FrontCopyMachine.rule,forgetNode,hd,h,forget_decorate,newborn]

theorem resident_iff : (i,Cell.core a rec) ∈ (decode r).nodes ↔
    (i,a) ∈ r.net.nodes ∧ rec = (records r i a,atNode r i a) := by
  constructor
  · intro mem
    obtain ⟨⟨j,b⟩,live,eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨live,rfl⟩
  · rintro ⟨live,rfl⟩
    exact List.mem_map.mpr ⟨_,live,rfl⟩

private theorem alloc (g : Net Tag) (rec : Nat → Tag → Record) : (decorate g rec).nextId = g.nextId := by
  obtain ⟨ns,ws⟩ := g
  induction ns with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨i,a⟩ := head
    exact congrArg (max (i+1)) ih

private theorem decorate_contract (g rhs : Net Tag) (before after_ born : Nat → Tag → Record)
    (i j : Nat) (a b : Tag)
    (kept : ∀ id tag, (id,tag) ∈ g.nodes → id ≠ i → id ≠ j → after_ id tag = before id tag)
    (added : ∀ slot tag, (slot,tag) ∈ rhs.nodes → after_ (g.nextId+slot) tag = born slot tag) :
    decorate (contract nativeSignature g i j a b rhs) after_ =
      contract (cellSignature Record Empty) (decorate g before) i j (.core a (before i a)) (.core b (before j b))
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
      exact congrArg (fun rec => (id,Cell.core tag rec)) (kept id tag live (bne_iff_ne.mp l) (bne_iff_ne.mp r))
    · apply List.map_congr_left
      rintro ⟨slot,tag⟩ mem
      exact congrArg (fun rec => (g.nextId+slot,Cell.core tag rec)) (added slot tag mem)
  · simp only [contract,alloc]
    rfl

private theorem patch_lookup (found : nativeRhs d a b = some rhs) (mem : (slot,tag) ∈ rhs.nodes) :
    rhs.nodes.lookup slot = some tag := by
  have all : (nativeRhs d a b).all (fun g => g.nodes.all fun v => g.nodes.lookup v.1 == some v.2) = true := by
    cases d <;> cases a <;> cases b <;> decide +kernel
  rw [found] at all
  exact beq_iff_eq.mp (List.all_eq_true.mp all _ mem)

/-- Native contractions update resident producer records solely from the two
    consumed parents. This equality is on concrete raw nets before quotienting. -/
theorem decode_successor (active : ActiveAt nativeSignature r.net i j a b)
    (found : nativeRhs (o r i j) a b = some rhs) :
    let f := frameOf o r i j a b
    let u : RefState := ⟨contract nativeSignature r.net i j a b rhs,f :: r.past⟩
    decode u = contract (cellSignature Record Empty) (decode r) i j (.core a (labels r i a)) (.core b (labels r j b))
      (decorate rhs (fun slot _ => newborn a b (labels r i a) (labels r j b) rhs f.action slot)) := by
  intro f u
  have edge : RefFire o r f u := .fire active found
  have common := RefState.initialNet_steps (Steps.cons ⟨f,edge⟩ .nil)
  have same := FrontCopySeed.seed_congr common
  have update : records u = FrontCopyReplay.advance (records r) f := by
    simp only [records,same]
    rfl
  apply decorate_contract
  · intro id tag live l rr
    have old := Net.lt_nextId_of_mem live
    have tree := SocketCausality.retained (Trace.cons edge .nil) live
      (fun e he => by obtain rfl := List.mem_singleton.mp he; exact ⟨l,rr⟩)
    exact Prod.ext (by simp [labels,update,FrontCopyReplay.advance,f,frameOf,old,l,rr]) tree
  · intro slot tag mem
    have fresh : ¬ r.net.nextId + slot < r.net.nextId := by omega
    have actual := (Lineage.actual_patch a b (o r i j)).trans found
    apply Prod.ext
    · simp only [labels,update,FrontCopyReplay.advance,f,frameOf,if_neg fresh]
      change ((nativeRhs ((actionOf a b (o r i j)).pairing.getD false) a b).bind _) = _
      simp [actual,newborn]
      rfl
    · change SocketCausality.extract u.initialNet (f :: r.past) (r.net.nextId+slot) tag = _
      rw [common,SocketCausality.extract]
      simp only [f,frameOf,if_neg fresh,Nat.add_sub_cancel_left]
      change ((nativeRhs ((actionOf a b (o r i j)).pairing.getD false) a b).bind _) = _
      simp [actual,patch_lookup found mem,newborn,parents,labels,atNode,guard]
      rfl

private theorem chosen (closed : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r)
    (live : ActiveAt nativeSignature r.net i j a b) :
    GroupedRequestOrigins.decision a b (records r i a) (records r j b) =
      some ((actionOf a b (compareRequests r i j)).pairing.getD false) := by
  by_cases both : a = .dupPos ∧ b = .dupNeg
  · obtain ⟨rfl,rfl⟩ := both
    obtain ⟨pos,_,hp⟩ := FrontCopyFanHistory.represents closed pre live.2.1 (.inl rfl)
    obtain ⟨neg,_,hn⟩ := FrontCopyFanHistory.represents closed pre live.2.2.1 (.inr rfl)
    rw [FrontCopyFanHistory.compare_eq closed pre live]
    simp [actionOf,FrontCopyReplay.oracle,GroupedRequestOrigins.decision,ResidualCommPatch.stored hp,
      ResidualCommPatch.stored hn]
  · simp [GroupedRequestOrigins.decision,actionOf,both]

/-- The parents at the actual raw principals carry their individual
    producer trees. The rule and its complete successor agree at these IDs. -/
theorem occurrence (closed : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r)
    (edge : RefFire compareRequests r f u) :
    let p : Node := .core f.action.positive (labels r f.positiveId f.action.positive)
    let n : Node := .core f.action.negative (labels r f.negativeId f.action.negative)
    ∃ patch, ActiveAt (cellSignature Record Empty) (decode r) f.positiveId f.negativeId p n ∧
      rule p n = some patch ∧ patch.commit = some f.action ∧
      decode u = contract (cellSignature Record Empty) (decode r) f.positiveId f.negativeId p n patch.rhs := by
  cases edge with
  | @fire i j a b rhs live found =>
    let f := frameOf compareRequests r i j a b
    let d := f.action.pairing.getD false
    have bit := chosen closed pre live
    have patchRule : nativeRhs d a b = some rhs := (Lineage.actual_patch ..).trans found
    have action : actionOf a b d = f.action := by
      by_cases pair : a = .dupPos ∧ b = .dupNeg <;> simp [actionOf,d,f,frameOf,pair]
    let pr := labels r i a
    let nr := labels r j b
    let patch : Patch Record Empty := ⟨decorate rhs (fun slot _ => newborn a b pr nr rhs f.action slot),some f.action⟩
    refine ⟨patch,⟨live.1,resident_iff.mpr ⟨live.2.1,rfl⟩,resident_iff.mpr ⟨live.2.2.1,rfl⟩,live.2.2.2⟩,?_,
      rfl,decode_successor live found⟩
    change rule (.core a pr) (.core b nr) = some patch
    change GroupedRequestOrigins.decision a b pr.1 nr.1 = some d at bit
    simp [rule,bit,patchRule,action,patch]

theorem native_step (closed : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r)
    (edge : RefFire compareRequests r f u) :
    Fire machine (graphOf (decode r)) (GroupedReferenceProjection.charge f) (graphOf (decode u)) := by
  obtain ⟨patch,live,hit,commit,after_⟩ := occurrence closed pre edge
  rw [after_]
  simpa only [commit,noManagers,GroupedReferenceProjection.charge] using Fire.fire (B := machine) live hit

theorem native_trace (closed : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (RefFire compareRequests) fs r u) :
    Trace (Fire machine) (fs.map GroupedReferenceProjection.charge) (graphOf (decode r)) (graphOf (decode u)) := by
  induction path generalizing k with
  | nil => exact .nil
  | cons edge _ ih => exact .cons (native_step closed pre edge) (ih (pre.snoc ⟨_,edge⟩))

theorem physical_step (closed : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r)
    (edge : Fire machine (graphOf (decode r)) c h) :
    ∃ f u, RefFire compareRequests r f u ∧ c = GroupedReferenceProjection.charge f ∧ graphOf (decode u) = h := by
  have wf : (decode r).WellFormed (cellSignature Record Empty) [.neg] := by
    change (decorate r.net _).wellFormedB _ _ = true
    rw [decorate_wf]
    exact reference_compiled_wellFormed closed pre
  obtain ⟨_,raw,rep⟩ := RepresentativeLift.lift_step (.of_wellFormed wf) edge
  cases raw with
  | @fire i j p n patch live hit =>
    cases p with
    | manager _ m => exact nomatch m
    | core a p =>
      cases n with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain ⟨pa,rfl⟩ := resident_iff.mp live.2.1
        obtain ⟨nb,rfl⟩ := resident_iff.mp live.2.2.1
        have active : ActiveAt nativeSignature r.net i j a b := ⟨live.1,pa,nb,live.2.2.2⟩
        obtain ⟨d,choice,more⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨rhs,found,eq⟩ := Option.bind_eq_some_iff.mp more
        cases eq
        have selected := chosen closed pre active
        obtain rfl := Option.some.inj (choice.symm.trans selected)
        have rule := (Lineage.actual_patch a b (compareRequests r i j)).symm.trans found
        have action : actionOf a b ((actionOf a b (compareRequests r i j)).pairing.getD false) =
            actionOf a b (compareRequests r i j) := by
          by_cases pair : a = .dupPos ∧ b = .dupNeg <;> simp [actionOf,pair]
        refine ⟨_,_,RefFire.fire active rule,?_,?_⟩
        · simp [GroupedReferenceProjection.charge,noManagers,frameOf,action]
        · rw [decode_successor active rule]
          simpa only [action,frameOf,labels] using rep

/-- Every physical schedule from the reachable decoration projects to an
    actual native trace with identical charges and producer-labelled endpoint. -/
theorem physical_trace (closed : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (Fire machine) cs (graphOf (decode r)) h) :
    ∃ fs u, Trace (RefFire compareRequests) fs r u ∧ cs = fs.map GroupedReferenceProjection.charge ∧
      graphOf (decode u) = h := by
  generalize rep : graphOf (decode r) = g at path
  induction path generalizing r k with
  | nil => exact ⟨[],_,.nil,rfl,rep⟩
  | cons edge _ ih =>
    obtain ⟨f,u,step,paid,after_⟩ := physical_step closed pre (rep ▸ edge)
    obtain ⟨fs,v,tail,charges,finish⟩ := ih (pre.snoc ⟨_,step⟩) after_
    exact ⟨f :: fs,v,.cons step tail,by simp [paid,charges],finish⟩

theorem terminal (closed : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (halt : Terminal (RefStep compareRequests) r) :
    Terminal (PhysStep machine) (graphOf (decode r)) := by
  rintro h ⟨c,edge⟩
  obtain ⟨f,u,step,_⟩ := physical_step closed pre edge
  exact halt u ⟨f,step⟩

end S8S10.PortOrigin.ProducerHistoryMachine
