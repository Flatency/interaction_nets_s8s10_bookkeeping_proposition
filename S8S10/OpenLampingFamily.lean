import S8S10.LampingFamilyAccess
import S8S10.OpenJointHistory
import S8S10.OpenPlacementResult

namespace S8S10.PortOrigin.OpenLampingFamily

open Lamping
open Source (Addr openSource innerRedex copyY openOccurrence)
open LampingProjection (encode direction AccessBinds FamilyAccess)

def afterOuter := (FiniteSourceHistory.step OpenLocalHistory.initial []).get (by decide)
private theorem outer : Lambda.BetaAt (encode openSource) [] (encode afterOuter.erase) := ⟨_,_,rfl,rfl⟩
def copies (i : Bool) := (copyY i ++ [Branch.body]).map direction
private def old : Lambda.RedexOcc (encode openSource) := ⟨innerRedex.map direction,_,rfl,by trivial⟩

/-- Compute the simultaneous Lamping endpoint from the outer substitution
    and the single inner redex in the original input. -/
theorem shared_stage : ∃ before after_, FamilyAccess (encode openSource) (encode afterOuter.erase)
    (encode Source.developed) [copies false,copies true] before after_ := by
  let ps := (Lambda.singleContraction outer).residualSet [old.val]
  have members : ps = [copies false,copies true] := by decide
  have endpoint : (Lambda.Marked.mark ps (encode afterOuter.erase)).dev.erase = encode Source.developed := by decide
  obtain ⟨before,after_,stage⟩ := LampingProjection.realize_copies
    ((LampingProjection.index_scoped openSource 0).mpr OpenPlacementResult.closed)
    outer old (by change ps ≠ []; rw [members]; simp)
  change FamilyAccess _ _ (Lambda.Marked.mark ps (encode afterOuter.erase)).dev.erase ps before after_ at stage
  exact ⟨before,after_,by rwa [endpoint,members] at stage⟩

/-- The physical half-port decoder gives two lists of candidate addresses;
    access in the Lamping graph tests the proposed binding. -/
def PortWire (g : AG.ActualNet (AG.Boundary (encode openSource)))
    (r : RefState) (pos neg : Nat) (i j : Bool) (v b : Addr) : Prop :=
  ∃ obs, openCut r pos neg = some obs ∧ internalAddress v ∈ obs.variables.get j ∧
    internalAddress b ∈ obs.binders.get i ∧ AccessBinds g.net (.inl ()) v b

theorem exact_wire (matching : AG.Matches g.net (.inl ()) (encode Source.developed))
    (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) :
    PortWire g r p n i j v b ↔ (v,b) = (openOccurrence i j,copyY i) := by
  have info : (openCut r p n).map Observation.developed = some Source.developed := by
    rw [open_first_cut o pre first live]
    decide +kernel
  obtain ⟨obs,read,same⟩ := Option.map_eq_some_iff.mp info
  have report := open_first_witnesses o pre first live i j
  simp only [cutWitnesses,read,Option.map_some,Option.some.injEq] at report
  have member := obs.mem_witnesses (i := i) (j := j) (occ := internalAddress v) (binder := internalAddress b)
  rw [report,same] at member
  simpa [PortWire,read,internalAddress,LampingProjection.accessBinds_iff _ _ matching] using member.symm

/-- Place a saved window's two relative addresses under its actual outer
    copy, found by its origin and the recorded use, without its physical ID. -/
def absolute (wire : OpenLocalHistory.Wire) : Option (Addr × Addr) := do
  let owner ← SourceMarkWords.address? afterOuter (SourceMarkWords.code ⟨Source.originalY,[wire.outerUse]⟩)
  return (owner ++ wire.occurrence,owner ++ wire.binder)

private theorem expected_absolute (i j : Bool) :
    absolute (OpenLocalHistory.expected i j) = some (openOccurrence i j,copyY i) := by
  cases i <;> cases j <;> decide

/-- Both independently exposed row histories have exactly the bindings
    observed in one reachable graph. Includes all unsuccessful binder
    proposals within an occupied cell. -/
theorem histories_agree :
    ∃ before after_, FamilyAccess (encode openSource) (encode afterOuter.erase)
      (encode Source.developed) [copies false,copies true] before after_ ∧
      ∀ {o k r p n moves}, Schedule.Steps (RefStep o) k Trace.openStart r →
        Trace.NoEarlierFan r → HistoryOracle.LiveFan r p n → OpenHistoryExtension.RowsSeen moves →
        (∀ i j v b, PortWire after_ r p n i j v b ↔
          ∃ ws, OpenHistoryMeeting.probe (moves i) r p n i j = some ws ∧ (v,b) ∈ ws.filterMap absolute) ∧
        ∀ d, PreservesBinding (fun i j => ∃ v b, PortWire after_ r p n i j v b) d ↔ d = false := by
  obtain ⟨before,after_,stage⟩ := shared_stage
  have matching := stage.after_matches
  refine ⟨before,after_,stage,?_⟩
  intro o k r p n moves pre first live seen
  constructor
  · intro i j v b
    rw [exact_wire matching pre first live,OpenHistoryExtension.physical_cells pre first live seen]
    simp [expected_absolute,eq_comm]
  · have occupied (i j : Bool) : ∃ v b, PortWire after_ r p n i j v b :=
      ⟨_,_,(exact_wire matching pre first live).mpr rfl⟩
    intro d
    cases d with
    | false => simp [PreservesBinding,Patch.supports_comm,occupied]
    | true =>
      exact ⟨fun fits => (by decide : ¬ Patch.supports true false true = true)
        ((fits false true).mpr (occupied false true)) |>.elim,fun h => by cases h⟩

end S8S10.PortOrigin.OpenLampingFamily
