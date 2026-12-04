import S8S10.ForkChildWindow

namespace S8S10.PortOrigin.ForkChildReference

open Source (Addr)
open Compiler.CompiledForks (Origin)
open CompilerForkPath (arm)
open ForkChildWindow (relative follow probe)
open SocketCausality (Tree atNode)
open Schedule (Steps)
open FrontCopyFanHistory (compareRequests)

structure Fork where
  inputId : Nat
  origin : Origin

def Fork.divider (f : Fork) := (GroupedRequestMachine.absoluteUses f.origin true).headD []
def Fork.tree (f : Fork) := Tree.input (.fork f.origin.owner f.divider)

/-- All node handles in a proposal refer to the original compiled binder
    trees. The moving positive port is specified by its native producers. -/
structure Proposal where
  outer : Fork
  inner : Fork
  parents : List (Bool × Fork)
  actual : Term

def Proposal.cut (m : Proposal) := m.outer.origin.owner.dropLast
def Proposal.owner (m : Proposal) := m.inner.origin.owner.drop (m.cut.length+1)
def Proposal.chain (m : Proposal) := m.parents.map fun (b,f) => (b,f.tree)
def Proposal.path (m : Proposal) := m.parents.reverse.map fun (b,f) => (f.inputId,b)
def Proposal.positive (m : Proposal) := follow (DynamicBinderAncestry.lamOut 2
  (.input (.lambda m.inner.origin.owner)) m.outer.tree) m.chain

/-- The compiler edges restrict the surviving columns at each crossed fork.
    The two current port groups are independently recovered and compared to
    the compiler's source occurrences before probing the root substitution. -/
structure Valid (r : RefState) (p n : Nat) (t : Term) (m : Proposal) : Prop where
  active : HistoryOracle.LiveFan r p n
  source : r.source? = some t
  outer : SourcePlacementRecovery.fork? r m.outer.inputId = some m.outer.origin
  inner : SourcePlacementRecovery.fork? r m.inner.inputId = some m.inner.origin
  ancestors : ∀ e ∈ m.parents, SourcePlacementRecovery.fork? r e.2.inputId = some e.2.origin
  crossed : m.parents.isEmpty = false
  linked : CompilerForkPath.linked r.initialNet (SourcePlacementRecovery.fork? r) m.path m.inner.inputId = true
  root : ForkChainMeeting.rootFork r.initialNet t m.inner.origin.owner =
    some (CompilerForkPath.first m.path m.inner.inputId)
  redex : Source.subtermAt t m.cut = some (.app (.lam m.outer.origin.body) m.actual)
  fn : m.outer.origin.owner = m.cut ++ [.fn]
  arg : m.inner.origin.owner = (m.cut ++ [.arg]) ++ m.owner
  positive : atNode r p .dupPos = some m.positive
  negative : atNode r n .dupNeg = some m.inner.tree
  ports : ∀ i, relative r p .dupPos m.outer.origin.owner i = some (arm m.outer.origin i) ∧
    relative r n .dupNeg m.inner.origin.owner i = some (arm m.inner.origin i)

def Covered (r : RefState) (p n : Nat) := ∃ t m, Valid r p n t m

theorem bindings (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r)
    (h : Valid r p n src m) :
    (∀ i j, probe r p n m.cut m.owner i j =
      some (SourceEventCells.pairs (arm m.outer.origin i) (arm m.inner.origin j))) ∧
    BindingChoice.select (probe r p n m.cut m.owner) = some false ∧ compareRequests r p n = false := by
  obtain rfl := Option.some.inj ((RefState.source_of_steps ct pre).symm.trans h.source)
  obtain ⟨cells,choice⟩ := ForkChildWindow.source_rectangle ct pre
    ((SourcePlacementRecovery.fork_of_steps ct pre _).symm.trans h.outer)
    ((SourcePlacementRecovery.fork_of_steps ct pre _).symm.trans h.inner) h.fn h.arg h.redex h.ports
  have distinct : m.outer.origin.owner ≠ m.inner.origin.owner := by
    rw [h.fn,h.arg,List.append_assoc]
    simp
  have bit := ForkChildWindow.local_comm ct pre m.chain h.positive h.negative distinct
  exact ⟨cells,choice,(FrontCopyFanHistory.compare_eq ct pre h.active).trans bit⟩

/-- A certificate survives every finite delay avoiding its two principals;
    this includes delays containing further, independent fan/fan interactions. -/
theorem Valid.delay (h : Valid r p n t m) (path : Schedule.Trace (RefFire prior) fs r u)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (p,n)) (wf : r.net.WellFormed nativeSignature boundary) :
    Valid u p n t m := by
  obtain ⟨live,_,away,_⟩ := PropagatedSocket.delay path skip wf h.active
  have x := SocketCausality.retained path h.active.2.1 (fun f hf => ⟨(away f hf).1,(away f hf).2.1⟩)
  have y := SocketCausality.retained path h.active.2.2.1 (fun f hf => ⟨(away f hf).2.2.1,(away f hf).2.2.2⟩)
  have net := RefState.initialNet_steps path.steps
  have src : u.source? = r.source? := congrArg (fun g => Readback.graphInput? (graphOf g)) net
  have forks : SourcePlacementRecovery.fork? u = SourcePlacementRecovery.fork? r := by
    funext id
    simp only [SourcePlacementRecovery.fork?,SourcePlacementRecovery.placement,src,net]
  refine ⟨live,src.trans h.source,forks ▸ h.outer,forks ▸ h.inner,forks ▸ h.ancestors,h.crossed,
    ?_,net ▸ h.root,h.redex,h.fn,h.arg,x.trans h.positive,y.trans h.negative,?_⟩
  · rw [net,forks]; exact h.linked
  · intro i
    simpa only [relative,x,y,net] using h.ports i

/-- Any former completion can still be used outside the proven class. -/
def extend (remaining : Paired) : Paired := fun r p n => ¬ Covered r p n ∧ remaining r p n

noncomputable abbrev reference (v : PublicPrefixReplay.Observers) (rem : Paired) :=
  PublicPrefixReplay.reference v (extend rem)

theorem public_choice (v : PublicPrefixReplay.Observers) (rem : Paired) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (h : Valid r p n src m) :
    reference v rem r p n = false := by
  classical
  rw [reference,PublicPrefixReplay.at_fan v _ ct pre h.active]
  have covered : Covered r p n := ⟨_,_,h⟩
  cases old : SourcePrefixReplay.semantic (PublicPrefixReplay.base v) r p n with
  | none => simp [extend,covered]
  | some b =>
    exact (PublicPrefixReplay.sound v ct pre h.active old).symm.trans (bindings ct pre h).2.2

theorem cross (v : PublicPrefixReplay.Observers) (rem : Paired) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (h : Valid r p n src m) :
    NestedSpreadReplay.Crosses r p n false (fun _ => reference v rem) :=
  NestedSpreadReplay.cross_of_answer ct pre h.active (bindings ct pre h).2.2 (fun _ => public_choice v rem ct pre h)

/-- The residual obligation is needed only after both the executable
    observers and the proper-child certificate miss. A further source
    window can discharge it using the existing finite-history search. -/
theorem meets_of_residual (v : PublicPrefixReplay.Observers) (rem : Paired)
    (cover : ∀ {A t k r p n}, t.Closed → Steps (RefStep compareRequests) k (refInit A t) r →
      HistoryOracle.LiveFan r p n → PublicPrefixReplay.base v r p n = none →
      ¬ Covered r p n →
      (∃ s b, FiniteSourceHistory.Reach (FiniteSourceHistory.initial t) s ∧
        FanBindingSearch.SourceWindow r p n s b) ∨ (compareRequests r p n = true ↔ rem r p n)) :
    let paired := NestedSpreadSpec.extendUsing (DynamicBinderSpec.query v.ann v.comm) (FanBindingSearch.extend (extend rem))
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend paired)) (reference v rem)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ SpreadCopyCompletion.Remaining := by
  apply DynamicBinderSpec.reference_meets_iff
  intro A t k r p n ct _ _ other _ pre live history identity residual fork nested spread crossing socket dynamic
  by_cases fresh : FanBindingSearch.Covered r p n
  · simp [FanBindingSearch.extend,fresh,(FanBindingSearch.agreement ct pre fresh).2]
  have off : r.source? ≠ some NestedProjectionMeeting.source := by
    simpa [RefState.source_of_steps ct pre] using other
  have miss : PublicPrefixReplay.base v r p n = none := by
    simp [PublicPrefixReplay.base,ForkChainSpec.query,ResidualSourceSpec.query,IdentityForkOracle.combined,
      HistoryOracle.queryWith,history,IdentityForkOracle.query,identity,residual,ForkChainMeeting.query,fork,
      NestedProjectionSpec.query,off,NestedSpreadTable.query,nested,OmegaSocketSpec.query,
      SpreadCopyPairingSpec.query,SpreadCopyDevelopment.queryWith,spread,SpreadCopyCrossing.queryWith,
      crossing,OmegaSocketCoverage.query,socket]
  by_cases child : Covered r p n
  · obtain ⟨src,m,h⟩ := child
    have covered : Covered r p n := ⟨src,m,h⟩
    simp [FanBindingSearch.extend,fresh,extend,covered,(bindings ct pre h).2.2]
  rcases cover ct pre live miss child with ⟨s,b,legal,window⟩ | agreement
  · have yes := (FanBindingSearch.support_window (RefState.source_of_steps ct pre)).mpr ⟨s,legal,window⟩
    simp [FanBindingSearch.support,DynamicBinderSpec.support,dynamic,fresh] at yes
  · simpa [FanBindingSearch.extend,fresh,extend,child] using agreement

/-- Total source coverage leaves just the terminal and conservative
    translation obligations of the original public specification. -/
theorem meets_of_windows (v : PublicPrefixReplay.Observers) (rem : Paired)
    (cover : ∀ {A t k r p n}, t.Closed → Steps (RefStep compareRequests) k (refInit A t) r →
      HistoryOracle.LiveFan r p n → PublicPrefixReplay.base v r p n = none →
      Covered r p n ∨ ∃ s b, FiniteSourceHistory.Reach (FiniteSourceHistory.initial t) s ∧
        FanBindingSearch.SourceWindow r p n s b) :
    let paired := NestedSpreadSpec.extendUsing (DynamicBinderSpec.query v.ann v.comm) (FanBindingSearch.extend (extend rem))
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend paired)) (reference v rem)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ SpreadCopyCompletion.Remaining := by
  apply meets_of_residual
  intro A t k r p n ct pre live miss absent
  exact Or.inl ((cover ct pre live miss).resolve_left absent)

private def exampleFork (id : Nat) (h : (Compiler.CompiledForks.rootLookup allLAPP ForkChildWindow.source id).isSome) :
    Fork := ⟨id,(Compiler.CompiledForks.rootLookup allLAPP ForkChildWindow.source id).get h⟩
private def exampleSite : Proposal :=
  ⟨exampleFork 4 (by decide),exampleFork 9 (by decide),[(true,exampleFork 8 (by decide))],ForkChildWindow.triple⟩

theorem example_valid : Valid ForkChildWindow.state 33 9 ForkChildWindow.source exampleSite := by
  constructor
  · unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
    decide +kernel
  · decide +kernel
  · rfl
  · rfl
  · intro e mem
    obtain rfl : e = (true,exampleFork 8 (by decide)) := by simpa [exampleSite] using mem
    rfl
  all_goals first | rfl | decide +kernel | intro i; cases i <;> decide +kernel

theorem example_cross (v : PublicPrefixReplay.Observers) (rem : Paired) :
    NestedSpreadReplay.Crosses ForkChildWindow.state 33 9 false (fun _ => reference v rem) := by
  obtain ⟨_,pre⟩ := ForkChildWindow.reached
  exact cross v rem (by simp [ForkChildWindow.source,ForkChildWindow.triple,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped])
    pre example_valid

theorem example_delayed (v : PublicPrefixReplay.Observers) (rem : Paired)
    (path : Schedule.Trace (RefFire compareRequests) fs ForkChildWindow.state r)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (33,9)) :
    NestedSpreadReplay.Crosses r 33 9 false (fun _ => reference v rem) := by
  obtain ⟨_,pre⟩ := ForkChildWindow.reached
  have ct : ForkChildWindow.source.Closed := by
    simp [ForkChildWindow.source,ForkChildWindow.triple,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  obtain ⟨_,start,_⟩ := pre.labels
  exact cross v rem ct (start.append path).steps
    (example_valid.delay path skip (reference_compiled_wellFormed ct pre))

end S8S10.PortOrigin.ForkChildReference
