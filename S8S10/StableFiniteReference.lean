import S8S10.CofinalTerminalObservations
import S8S10.FiniteSourceReportDepth
import S8S10.PhysicalAddressReadback

namespace S8S10.PortOrigin.StableFiniteReference

open Lamping
open StableTerminalObservations (Row rows graphView guarded initialGraph)
open CofinalTerminalObservations (SourceRow)
open CompleteKeyReference (Reports)
open CompleteKeySpecification (Contract Halt)
open FiniteSourceReportDepth (bounded)

abbrev AfterEveryPrefix (t : Term) (rs : List Row) :=
  ∀ {g ss}, AG.GraphTrace (initialGraph t) g ss →
    ∃ h ds, AG.GraphTrace g h ds ∧ ∀ r ∈ rs, guarded r.1 (graphView h (.inl ())) r.2

/-- Separate ordinary source observations suffice, whatever upstream graph
    prefix the checker has already chosen. This includes partial observations. -/
theorem finite_rows (ct : t.Closed) (rs : List Row) :
    AfterEveryPrefix t rs ↔ ∀ r ∈ rs, SourceRow t r := by
  constructor
  · intro all_ r mem
    obtain ⟨h,ds,go,seen⟩ := all_ (g := initialGraph t) (.iso (.refl _))
    exact (CofinalTerminalObservations.graphRow_iff ct r).mp ⟨h,ds,go,seen r mem⟩
  · intro hits _ _ pre
    exact CofinalTerminalObservations.realize ct pre rs hits

theorem normalForm_iff (ct : t.Closed) (v : Term) :
    t.NormalFormOf v ↔ AfterEveryPrefix t (rows v) :=
  (StableTerminalObservations.normalForm_iff t v).trans (finite_rows ct _).symm

/-- Native halt is whole-net halt for the supplied annotation. The physical
    terminal observation chooses its own output independently of the source.
    The graph extensions are logical witnesses, with no scheduling or cost
    obligation for an implementation. -/
def TerminalRows (D : Reports) (obs : ReferenceObservation) : Prop :=
  ∀ {A t fs z}, t.Closed → Halt D A t fs z →
    ∃ v, obs.denotes z v ∧ AfterEveryPrefix t (rows v)

theorem terminal_iff (D : Reports) (obs : ReferenceObservation) :
    CompleteKeyLampingStandard.EndsAtNeeded D obs ↔ TerminalRows D obs := by
  rw [StableTerminalObservations.endsAtNeeded_iff]
  constructor
  · intro holds A t fs z ct stop
    obtain ⟨v,read,paths⟩ := holds ct stop
    exact ⟨v,read,(finite_rows ct _).mpr (fun r mem => (CofinalTerminalObservations.graphRow_iff ct r).mp (paths r mem))⟩
  · intro holds A t fs z ct stop
    obtain ⟨v,read,paths⟩ := holds ct stop
    exact ⟨v,read,fun r mem => (CofinalTerminalObservations.graphRow_iff ct r).mpr ((finite_rows ct _).mp paths r mem)⟩

/-- The full reference acceptance criterion, before choosing any local BK. -/
theorem contract_iff (D : Reports) (obs : ReferenceObservation) :
    Contract D obs ↔ FiniteSourceReportDepth.Decisions D ∧
      (∀ n, TerminalRows (bounded D n) obs) ∧ FiniteSourceReportDepth.Backwards D := by
  simp only [FiniteSourceReportDepth.contract_iff,terminal_iff]

/-- A fixed candidate's graph-only decoder may use retained sharing
    information. The same address criterion checks its own actual halts. -/
theorem physical_iff (meaning : Paired) (o : Oracle) (B : Implementation R M) (I : Interpretation R M)
    (view : PhysicalAddressReadback.View R M V) (answer : AddressReadback.Decoder V) (F : Cost.Bound) :
    MeetsSpec meaning o B I (PhysicalAddressReadback.read view answer) F obs ↔
      ReferenceAdequate meaning o obs ∧ CostBound o B F ∧ PhysicalAddressReadback.Structural o B I ∧
      ∀ h : PhysicalAddressReadback.Halt B, ∃ v,
        PhysicalAddressReadback.read view answer h.state.val v ∧ AfterEveryPrefix h.t (rows v) := by
  rw [PhysicalAddressReadback.fixed_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro h
  rw [AddressLampingPaths.certificate_iff h.closed]
  exact exists_congr (fun v => and_congr_right (fun _ => normalForm_iff h.closed v))

end S8S10.PortOrigin.StableFiniteReference

