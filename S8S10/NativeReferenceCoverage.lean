import S8S10.NativeBalancedFanReadSyntax
import S8S10.NativePositiveFanOrigin
import S8S10.NativeFanFreeCleanup

namespace S8S10.PortOrigin.NativeReferenceCoverage

open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Contract Halt)
open LampingPublicCriterion (retained)
open ScopedReferenceReading (reading projects)
open NativeReferenceObligations (scopedResult)
open NativeCheckpointCoverage (covered)
open SourceTableSemantics (Fires Reader)

/-- The input wires and the keys recovered from their producers determine
    each push and pop. No source normal form is an argument of this test. -/
def keyedRead (r : RefState) (v : Term) : Prop :=
  ∃ fuel, NativeBalancedFanRead.rawRead r.net (NativeRetainedFanNames.labelKey r)
    fuel [] (fun _ => []) (.pin 0) = some v

/-- Syntax and its lexical binder can be given directly on actual wires.
    Finite balanced fan corridors supply a terminating keyed computation. -/
theorem keyed_of_tree (wf : r.net.WellFormed nativeSignature [pol])
    (tree : NativeBalancedFanRead.BoundTree (RootComponentProjection.part r.net (NativeRetainedFanNames.labelKey r))
      [] (.pin 0) v) : keyedRead r v := by
  obtain ⟨k,read⟩ := tree.unique_frames.read
  have raw := NativeBalancedFanRead.raw_eq wf (NativeRetainedFanNames.labelKey r) k [] (fun _ => []) (e := .pin 0) rfl
  exact ⟨k,raw.symm.trans (read 0 _)⟩

/-- When the raw, keyed traversal succeeds, it supplies both the finite
    execution of the public scope reader and the exact de Bruijn term.
    This equivalence holds at a finite checkpoint, before any halt test. -/
theorem keyed_result (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (raw : keyedRead r v) :
    scopedResult t (retained r) ↔ v.normal = true ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  obtain ⟨_,hit⟩ := raw
  have seen := NativeBalancedFanRead.raw_reachable ct pre hit
  constructor
  · rintro ⟨w,j,run,normal,conv⟩
    have publicRead : reading.denotes (retained r) w := ⟨j,run⟩
    exact reading.unique publicRead seen ▸ And.intro normal conv
  · rintro ⟨normal,conv⟩
    obtain ⟨fuel,run⟩ := seen
    exact ⟨v,fuel,run,normal,conv⟩

/-- For a terminal that ordinary syntax cannot read, a successful keyed
    physical traversal leaves only normality and source conversion. Full
    scope search is still required outside this sufficient native class. -/
def remainingScopes (t : Term) (r : RefState) : Prop :=
  (∀ v, keyedRead r v → v.normal = true ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
  ((¬ ∃ v, keyedRead r v) → scopedResult t (retained r))

theorem remainingScopes_iff (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    remainingScopes t r ↔ scopedResult t (retained r) := by
  constructor
  · rintro ⟨success,miss⟩
    by_cases h : ∃ v, keyedRead r v
    · obtain ⟨v,hit⟩ := h
      exact (keyed_result ct pre hit).mpr (success v hit)
    · exact miss h
  · exact fun good => ⟨fun _ hit => (keyed_result ct pre hit).mp good,fun _ => good⟩

def frontier (R : Reader) (t : Term) : Prop :=
  ∃ fs r, Schedule.Trace (Fires R t) fs (refInit allLAPP t) r ∧ NativeFanFreeCleanup.front r.net = true

/-- The public reference contract on all terms, placements and schedules.
    Each restriction here is discharged by a proof about native traces. -/
theorem contract_iff (D : Reports) : Contract D (reading.observe retained) ↔
    LampingReportAgreement.StableBindings (reader D) ReachableSourceReference.closedInputs ∧
    (∀ {A t fs r v}, t.Closed → Halt D A t fs r → covered fs = false → ReadsRoot r.net v →
      Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
    (∀ {A t fs r}, t.Closed → Halt D A t fs r → covered fs = false → (¬ ∃ v, ReadsRoot r.net v) →
      remainingScopes t r) ∧
    (∀ {t u}, t.Closed → ¬ t.Affine → ¬ LampingCommCriterion.Covered t → t.nextBeta = some u →
      frontier (reader D) u → frontier (reader D) t) := by
  rw [NativeCheckpointCoverage.contract_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr
  · constructor
    · intro scopes A t fs r ct hd check miss
      obtain ⟨_,run⟩ := FiniteNativeReplay.fixed hd.1
      exact (remainingScopes_iff ct run.steps).mpr (scopes ct hd check miss)
    · intro scopes A t fs r ct hd check miss
      obtain ⟨_,run⟩ := FiniteNativeReplay.fixed hd.1
      exact (remainingScopes_iff ct run.steps).mp (scopes ct hd check miss)
  · exact (NativeFrozenCleanup.expansion_iff (reader D)).symm.trans (NativeFanFreeCleanup.expansion_iff (reader D))

end S8S10.PortOrigin.NativeReferenceCoverage
