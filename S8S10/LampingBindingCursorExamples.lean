import S8S10.LampingRootFanBindings
import S8S10.LampingReferenceChoices

namespace S8S10.PortOrigin.LampingBindingCursorExamples

open Lamping
open AG.Readback (ExecutableNet ReadbackDomain)
open LampingProjection (FamilyAccess encode)
open LampingRootFanBindings (lookup lookup_some)

private theorem executable_after (stage : FamilyAccess src mid dst members before after_) :
    ∃ target : ExecutableNet (AG.Boundary src), target.graph = after_ := by
  obtain ⟨entry,_,exposed,_,_,_,end_,_⟩ := stage
  exact ⟨exposed.betaRecipe.target,end_.symm⟩

/-- The two native half-port decoders can come from independently scheduled
    encounters. The returned graph edges are obtained by running both cursors
    on one reachable AG graph, including for proposals from different calls. -/
def repeatedProbe (target : ExecutableNet (AG.Boundary (encode RepeatedSource.source)))
    (domain : ReadbackDomain target.graph.net (.inl ())) (row : RefState) (p : Nat) (col : RefState) (n : Nat)
    (x y : Bool) := do
  let owner ← RepeatedLampingFamily.pinAddress row p x
  let use ← RepeatedLampingFamily.pinAddress col n y
  lookup target (.inl ()) domain use owner

theorem repeated :
    ∃ before, ∃ target : ExecutableNet (AG.Boundary (encode RepeatedSource.source)),
      FamilyAccess (encode RepeatedSource.source) (encode RepeatedSource.afterOuter.erase)
        (encode RepeatedLampingFamily.developed.erase) [RepeatedLampingFamily.cut false,RepeatedLampingFamily.cut true]
        before target.graph ∧ ∃ domain : ReadbackDomain target.graph.net (.inl ()),
      ∀ {o k row p n i q h col a b m},
        Schedule.Steps (RefStep o) k RepeatedTrace.initial row → RepeatedRecognition.Exposes row p n i →
        Schedule.Steps (RefStep q) h RepeatedTrace.initial col → RepeatedRecognition.Exposes col a b m →
        ∀ x y, (repeatedProbe target domain row p col b x y).isSome = true ↔ i = m ∧ x = y := by
  obtain ⟨before,after_,stage,_⟩ := RepeatedLampingFamily.two_calls
  obtain ⟨target,rfl⟩ := executable_after stage
  obtain ⟨_,trace⟩ := stage.reachable
  let domain := LampingBindingCursor.trace_domain
    ((LampingProjection.index_scoped _ 0).mpr RepeatedCoverageFrontier.closed) trace
  refine ⟨before,target,stage,domain,?_⟩
  intro o k row p n i q h col a b m pre first other second x y
  rw [← RepeatedLampingFamily.pin_binds_iff stage.after_matches pre first other second]
  simp [repeatedProbe,RepeatedLampingFamily.PinBinds,(RepeatedLampingFamily.pins pre first x).1,
    (RepeatedLampingFamily.pins other second y).2,lookup_some target domain stage.after_matches]

/-- Every exposing native prefix returns the same actual list of graph
    edges for a fixed pair of dynamic calls and branches. -/
theorem repeated_edges (target : ExecutableNet (AG.Boundary (encode RepeatedSource.source)))
    (domain : ReadbackDomain target.graph.net (.inl ()))
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r) (live : RepeatedRecognition.Exposes r p n i)
    (other : Schedule.Steps (RefStep q) h RepeatedTrace.initial s) (later : RepeatedRecognition.Exposes s a b m) :
    repeatedProbe target domain r p s b x y = lookup target (.inl ()) domain
      (RepeatedLocalHistory.underLambda m ++ RepeatedLocalHistory.occurrence y)
      (RepeatedLocalHistory.underLambda i ++ RepeatedLocalHistory.binder x) := by
  simp [repeatedProbe,(RepeatedLampingFamily.pins pre live x).1,(RepeatedLampingFamily.pins other later y).2]

def openProbe (target : ExecutableNet (AG.Boundary (encode Source.openSource)))
    (domain : ReadbackDomain target.graph.net (.inl ())) (r : RefState) (p n : Nat) (x y : Bool)
    (v owner : Source.Addr) := do
  let cut ← openCut r p n
  guard (internalAddress v ∈ cut.variables.get y ∧ internalAddress owner ∈ cut.binders.get x)
  lookup target (.inl ()) domain v owner

private theorem open_probe_iff (target : ExecutableNet (AG.Boundary (encode Source.openSource)))
    (domain : ReadbackDomain target.graph.net (.inl ()))
    (matching : AG.Matches target.graph.net (.inl ()) (encode Source.developed)) :
    (openProbe target domain r p n x y v owner).isSome = true ↔
      OpenLampingFamily.PortWire target.graph r p n x y v owner := by
  cases found : openCut r p n with
  | none => simp [openProbe,OpenLampingFamily.PortWire,found]
  | some cut =>
    by_cases hit : internalAddress v ∈ cut.variables.get y ∧ internalAddress owner ∈ cut.binders.get x
    · simp [openProbe,OpenLampingFamily.PortWire,found,hit.1,hit.2,guard,lookup_some target domain matching]
    · simp [openProbe,OpenLampingFamily.PortWire,found,hit,guard,bind,failure]
      exact fun hv ho _ => hit ⟨hv,ho⟩

theorem open_crossing :
    ∃ before, ∃ target : ExecutableNet (AG.Boundary (encode Source.openSource)),
      FamilyAccess (encode Source.openSource) (encode OpenLampingFamily.afterOuter.erase) (encode Source.developed)
        [OpenLampingFamily.copies false,OpenLampingFamily.copies true] before target.graph ∧
      ∃ domain : ReadbackDomain target.graph.net (.inl ()), ∀ {o k r p n},
        Schedule.Steps (RefStep o) k Trace.openStart r → Trace.NoEarlierFan r → HistoryOracle.LiveFan r p n →
        ∀ x y v owner, (openProbe target domain r p n x y v owner).isSome = true ↔
          (v,owner) = (Source.openOccurrence x y,Source.copyY x) := by
  obtain ⟨before,after_,stage⟩ := OpenLampingFamily.shared_stage
  obtain ⟨target,rfl⟩ := executable_after stage
  obtain ⟨_,trace⟩ := stage.reachable
  let domain := LampingBindingCursor.trace_domain
    ((LampingProjection.index_scoped _ 0).mpr OpenPlacementResult.closed) trace
  refine ⟨before,target,stage,domain,?_⟩
  intro o k r p n pre first live x y v owner
  exact (open_probe_iff _ _ stage.after_matches).trans (OpenLampingFamily.exact_wire stage.after_matches pre first live)

end S8S10.PortOrigin.LampingBindingCursorExamples
