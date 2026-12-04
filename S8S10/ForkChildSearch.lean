import S8S10.ForkChildReference

namespace S8S10.PortOrigin.ForkChildSearch

open ForkChildReference (Fork Proposal Valid Covered)
open SocketCausality (Tree atNode)
open DynamicBinderAncestry (commOut lamOut)

deriving instance DecidableEq for Compiler.CompiledForks.Origin

private instance (r : RefState) (p n : Nat) : Decidable (HistoryOracle.LiveFan r p n) := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  infer_instance

private instance (r : RefState) (p n : Nat) (t : Term) (m : Proposal) : Decidable (Valid r p n t m) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a,b,c,d,e,f,g,h,i,j,k,l,n,z⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l,n,z⟩,
     fun h => ⟨h.active,h.source,h.outer,h.inner,h.ancestors,h.crossed,h.linked,h.root,
       h.redex,h.fn,h.arg,h.positive,h.negative,h.ports⟩⟩

private def forks (r : RefState) : List Fork :=
  r.initialNet.nodes.filterMap fun (id,tag) => do
    guard (tag == .dupNeg)
    return ⟨id,← SourcePlacementRecovery.fork? r id⟩

private theorem compiled_fork (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    {f : Fork} (found : SourcePlacementRecovery.fork? r f.inputId = some f.origin) : f ∈ forks r := by
  have mem := (SourcePlacementRecovery.fork_domain ct pre _).mp (Option.isSome_iff_exists.mpr ⟨_,found⟩)
  exact List.mem_filterMap.mpr ⟨(f.inputId,.dupNeg),mem,by simp [guard,found]⟩

/-- The positive causal tree bounds the search. Every COMM consumes one
    level, and only compiler forks with the observed negative name are tried. -/
private def parse (fs : List Fork) : Tree → List (Fork × List (Bool × Fork))
  | .input _ => []
  | .output action slot pos neg =>
    let matching := fs.filter (fun f => f.tree == neg)
    if action = actionOf .dupPos .dupNeg false then
      let earlier := parse fs pos
      matching.flatMap fun f => earlier.map fun (outer,parents) => (outer,(slot == 3,f) :: parents)
    else matching.map fun f => (f,[])

private theorem parse_complete (fs : List Fork) (root : Fork) (obj : Source.Addr)
    (base : root ∈ fs) (parents : List (Bool × Fork)) (known : ∀ e ∈ parents, e.2 ∈ fs) :
    (root,parents) ∈ parse fs (ForkChildWindow.follow (lamOut 2 (.input (.lambda obj)) root.tree)
      (parents.map fun (b,f) => (b,f.tree))) := by
  induction parents with
  | nil =>
    simp [ForkChildWindow.follow,lamOut,parse,actionOf,base]
  | cons head parents ih =>
    obtain ⟨b,f⟩ := head
    have h := ih (fun e he => known e (.tail _ he))
    simp only [List.map_cons,ForkChildWindow.follow,commOut,parse]
    apply List.mem_flatMap.mpr
    refine ⟨f,List.mem_filter.mpr ⟨known _ (.head _),by simp⟩,?_⟩
    exact List.mem_map.mpr ⟨_,h,by cases b <;> rfl⟩

def proposals (r : RefState) (t : Term) (x y : Tree) : List Proposal :=
  let fs := forks r
  (parse fs x).flatMap fun (outer,parents) =>
    match Source.subtermAt t outer.origin.owner.dropLast with
    | some (.app _ arg) => (fs.filter fun f => f.tree == y).map fun inner => ⟨outer,inner,parents,arg⟩
    | _ => []

def find (r : RefState) (p n : Nat) : Option Proposal := do
  guard (decide (HistoryOracle.LiveFan r p n))
  let t ← r.source?
  let x ← atNode r p .dupPos
  let y ← atNode r n .dupNeg
  (proposals r t x y).find? (fun m => decide (Valid r p n t m))

theorem sound (h : find r p n = some m) : ∃ t, Valid r p n t m := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨t,of_decide_eq_true (List.find?_some (p := fun m => decide (Valid r p n t m)) h)⟩

/-- Every compiler-anchored chain is enumerated, including the root
    before it has crossed any fork. Consumers filter their own sites. -/
theorem mem_proposals (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    {m : Proposal} (outer : SourcePlacementRecovery.fork? r m.outer.inputId = some m.outer.origin)
    (inner : SourcePlacementRecovery.fork? r m.inner.inputId = some m.inner.origin)
    (ancestors : ∀ e ∈ m.parents, SourcePlacementRecovery.fork? r e.2.inputId = some e.2.origin)
    (redex : Source.subtermAt src m.cut = some (.app (.lam m.outer.origin.body) m.actual)) :
    m ∈ proposals r src m.positive m.inner.tree := by
  have root := compiled_fork ct pre outer
  have innerMem := compiled_fork ct pre inner
  have parsed := parse_complete (forks r) m.outer m.inner.origin.owner root m.parents
    (fun e he => compiled_fork ct pre (ancestors e he))
  apply List.mem_flatMap.mpr
  refine ⟨(m.outer,m.parents),parsed,?_⟩
  change m ∈ (match Source.subtermAt src m.cut with | some (.app _ arg) => _ | _ => [])
  rw [redex]
  exact List.mem_map.mpr ⟨m.inner,List.mem_filter.mpr ⟨innerMem,by simp⟩,rfl⟩

theorem proposals_congr (base : r.initialNet = u.initialNet) :
    proposals r t x y = proposals u t x y := by
  have src : r.source? = u.source? := congrArg (fun g => Readback.graphInput? (graphOf g)) base
  simp only [proposals,forks,SourcePlacementRecovery.fork?,SourcePlacementRecovery.placement,src,base]

theorem complete (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (h : Valid r p n src m) : (find r p n).isSome := by
  have member := mem_proposals ct pre h.outer h.inner h.ancestors h.redex
  simpa [find,h.active,h.source,h.positive,h.negative,guard] using
    (List.find?_isSome.mpr ⟨m,member,by simp [h]⟩ :
      ((proposals r src m.positive m.inner.tree).find? (fun m => decide (Valid r p n src m))).isSome)

theorem covered_iff (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    (find r p n).isSome ↔ Covered r p n := by
  constructor
  · intro yes
    obtain ⟨m,h⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨src,v⟩ := sound h
    exact ⟨src,m,v⟩
  · rintro ⟨src,m,h⟩
    exact complete ct pre h

/-- Once the source coordinates have been found, read the actual four
    bindings rather than returning a bit on recognition alone. -/
def query (r : RefState) (p n : Nat) := do
  let m ← find r p n
  BindingChoice.select (ForkChildWindow.probe r p n m.cut m.owner)

theorem query_iff (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    query r p n = some b ↔ Covered r p n ∧ b = false := by
  cases h : find r p n with
  | none =>
    have off : ¬ Covered r p n := fun yes => by
      have found := (covered_iff ct pre).mpr yes
      simp [h] at found
    simp [query,h,off]
  | some m =>
    obtain ⟨src,valid⟩ := sound h
    have covered : Covered r p n := ⟨src,m,valid⟩
    simp [query,h,covered,(ForkChildReference.bindings ct pre valid).2.1,eq_comm]

def base (v : PublicPrefixReplay.Observers) : SourcePrefixReplay.Lookup := fun r p n =>
  PublicPrefixReplay.base v r p n <|> query r p n

theorem semantic_sound (v : PublicPrefixReplay.Observers) (ct : t.Closed)
    (pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n)
    (hit : SourcePrefixReplay.semantic (base v) r p n = some b) :
    FrontCopyFanHistory.compareRequests r p n = b := by
  cases old : PublicPrefixReplay.base v r p n with
  | some d =>
    apply PublicPrefixReplay.sound v ct pre live
    simpa [SourcePrefixReplay.semantic,base,old] using hit
  | none =>
    cases child : query r p n with
    | none =>
      apply PublicPrefixReplay.sound v ct pre live
      simpa [SourcePrefixReplay.semantic,base,old,child] using hit
    | some d =>
      obtain ⟨⟨src,m,h⟩,rfl⟩ := (query_iff ct pre).mp child
      obtain rfl : false = b := by simpa [SourcePrefixReplay.semantic,base,old,child] using hit
      exact (ForkChildReference.bindings ct pre h).2.2

theorem at_fan (v : PublicPrefixReplay.Observers) (rem : Paired) (ct : t.Closed)
    (pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) :
    open Classical in ForkChildReference.reference v rem r p n =
      (SourcePrefixReplay.semantic (base v) r p n).getD (decide (rem r p n)) := by
  classical
  cases q : query r p n with
  | none =>
    have off : ¬ Covered r p n := fun hit => by
      have yes := (query_iff ct pre).mpr ⟨hit,rfl⟩
      simp [q] at yes
    rw [ForkChildReference.reference,PublicPrefixReplay.at_fan v _ ct pre live]
    simp [SourcePrefixReplay.semantic,base,q,ForkChildReference.extend,off]
  | some b =>
    obtain ⟨⟨src,m,h⟩,rfl⟩ := (query_iff ct pre).mp q
    rw [ForkChildReference.public_choice v rem ct pre h]
    cases old : PublicPrefixReplay.base v r p n with
    | none => simp [SourcePrefixReplay.semantic,base,old,q]
    | some d =>
      have yes : SourcePrefixReplay.semantic (PublicPrefixReplay.base v) r p n = some d := by
        simp [SourcePrefixReplay.semantic,old]
      have bit := (ForkChildReference.bindings ct pre h).2.2.symm.trans (PublicPrefixReplay.sound v ct pre live yes)
      simpa [SourcePrefixReplay.semantic,base,old] using bit

/-- The executable finite criterion now includes inherited COMM columns.
    Its fuel only bounds the other observers' marked beta-script search. -/
theorem replay_iff (v : PublicPrefixReplay.Observers) (ct : t.Closed)
    (pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) k (refInit A t) r)
    (path : Schedule.Trace (RefFire FrontCopyFanHistory.compareRequests) frames r u) :
    (∀ rem, Schedule.Trace (RefFire (ForkChildReference.reference v rem)) frames r u) ↔
      ∃ m, ∀ l ≥ m, SourcePrefixReplay.accepts (SourcePrefixReplay.bounded (base v) l) r.past frames = true :=
  PublicPrefixReplay.reference_iff_of_lookup (base v) (ForkChildReference.reference v)
    (fun rem {_ _ _ _} reach live => at_fan v rem ct reach live) pre path

theorem example_query : query ForkChildWindow.state 33 9 = some false := by decide +kernel

def afterChild := Nat.repeat (ReferenceDriver.tick FrontCopyFanHistory.compareRequests) 11
  (refInit allLAPP ForkChildWindow.source)

/-- Certify the prefix from compilation, not only the local crossing. The
    two fan frames are both COMM, the latter using the proper child window. -/
theorem eleven :
    afterChild.past.length = 11 ∧ afterChild.past.reverse.filterMap (fun f => f.action.pairing) = [false,false] ∧
    ∀ v rem, Schedule.Trace (RefFire (ForkChildReference.reference v rem)) afterChild.past.reverse
      (refInit allLAPP ForkChildWindow.source) afterChild := by
  have ct : ForkChildWindow.source.Closed := by
    simp [ForkChildWindow.source,ForkChildWindow.triple,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  let v : PublicPrefixReplay.Observers := ⟨HistoryOracle.witness,fun _ => ⟨[],[]⟩,fun _ => ⟨[],[],[]⟩⟩
  have ok : SourcePrefixReplay.accepts (SourcePrefixReplay.bounded (base v) 0) [] afterChild.past.reverse := by
    decide +kernel
  obtain ⟨_,steps⟩ := ReferenceDriver.repeat_prefix FrontCopyFanHistory.compareRequests 11
    (refInit allLAPP ForkChildWindow.source)
  obtain ⟨fs,run,_⟩ := steps.labels
  have hist : afterChild.past = fs.reverse ++ [] := FixedReference.past_of_trace run
  have path : Schedule.Trace (RefFire FrontCopyFanHistory.compareRequests) afterChild.past.reverse
      (refInit allLAPP ForkChildWindow.source) afterChild := by simpa [hist] using run
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro w rem
  have cert := (replay_iff v ct .nil path).mpr ⟨0,fun _ le => SourcePrefixReplay.enlarge ok le⟩ rem
  exact (PublicPrefixReplay.observer_trace v w (ForkChildReference.extend rem) ct .nil path).mp cert

/-- At the next scheduled pair the old negative compiler fork has been
    replaced by a LAPP output. The remaining relation still matters here
    for every source observer and every search depth. -/
theorem next_operand (v : PublicPrefixReplay.Observers) :
    (∀ m, SourcePrefixReplay.bounded (base v) m afterChild 37 20 = none) ∧
    (open Classical in ∀ rem, ForkChildReference.reference v rem afterChild 37 20 = decide (rem afterChild 37 20)) := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix FrontCopyFanHistory.compareRequests 11
    (refInit allLAPP ForkChildWindow.source)
  have ct : ForkChildWindow.source.Closed := by
    simp [ForkChildWindow.source,ForkChildWindow.triple,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  let fixed : PublicPrefixReplay.Observers := ⟨HistoryOracle.witness,fun _ => ⟨[],[]⟩,fun _ => ⟨[],[],[]⟩⟩
  have old : PublicPrefixReplay.base v afterChild 37 20 = none :=
    (PublicPrefixReplay.base_eq v fixed ct pre).trans (by decide +kernel)
  have noChild : query afterChild 37 20 = none := by decide +kernel
  have noComm : DynamicBinderMeeting.locate afterChild 37 20 = none := by decide +kernel
  have noAnn : FrozenFanContact.locate afterChild 37 20 = none := by decide +kernel
  have absent (ms : List Source.Addr) (b : Bool) : ¬ FanBindingSearch.Witness afterChild 37 20 ms b := by
    cases b <;> simp [FanBindingSearch.Witness,DynamicBinderMeeting.query,FrozenFanContact.query,noComm,noAnn]
  have live : HistoryOracle.LiveFan afterChild 37 20 := by
    unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
    decide +kernel
  constructor
  · intro m
    cases hit : FanBindingSearch.answer afterChild 37 20 m with
    | none => simp [SourcePrefixReplay.bounded,base,old,noChild,hit]
    | some b => obtain ⟨ms,_,yes⟩ := FanBindingSearch.answer_iff.mp hit; exact (absent ms b yes).elim
  · intro rem
    rw [at_fan (r := afterChild) v rem ct pre live]
    cases hit : FanBindingSearch.support afterChild 37 20 with
    | none => simp [SourcePrefixReplay.semantic,base,old,noChild,hit]
    | some b => obtain ⟨ms,yes⟩ := FanBindingSearch.support_iff.mp hit; exact (absent ms b yes).elim

end S8S10.PortOrigin.ForkChildSearch
