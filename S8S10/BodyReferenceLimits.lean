import S8S10.NativeHaltCriterion
import S8S10.GroupedConservativeGap
import S8S10.BodyPlacementAudit
import S8S10.EagerBodyReports

namespace S8S10.PortOrigin.BodyReferenceLimits

open GroupedSelfLive (src nf closed normalized)
open BodyReportExtension (raw meaning)
open SourceReportSchedules (reader)
open NativeHaltCriterion (NativeHalt Operational)
open ReachableSourceReference (closedInputs Represents)

/-- A normalizing closed term, on the conservative translation, for which
    no schedule of the current source interpretation can halt natively. -/
theorem frozen_no_halt : ¬ ∃ fs z, NativeHalt meaning allLAPP src fs z :=
  NativeHaltCriterion.no_halt_of_missing (PositiveReportSupport.consistent raw) closed
    GroupedConservativeGap.body_legal (GroupedConservativeGap.both_live false) (GroupedConservativeGap.both_missing false)

theorem mixed_no_halt : ¬ ∃ fs z, NativeHalt meaning BodyPlacementGap.place src fs z :=
  NativeHaltCriterion.no_halt_of_missing (PositiveReportSupport.consistent raw) closed
    (BodyPlacementGap.prefix_ (reader meaning)) BodyPlacementGap.live.1 BodyPlacementGap.waiting

/-- The two placement bits identified by the native prefix suffice for
    the same conclusion, regardless of the other four application marks. -/
theorem mixed_family_no_halt (marked : BodyPlacementAudit.expected A = true) :
    ¬ ∃ fs z, NativeHalt meaning A src fs z := by
  obtain ⟨_,_,_,_,path,live,_,missing⟩ := BodyPlacementAudit.gap A marked
  exact NativeHaltCriterion.no_halt_of_missing (PositiveReportSupport.consistent raw) closed path live missing

/-- This failure is independent of the observer, including those that
    retain all bookkeeping. The witness violates the frozen obligation. -/
theorem no_reference (obs : ReferenceObservation) : ¬ ∃ o, Represents (reader meaning) closedInputs o ∧
    ReferenceAdequate (SourceTableReference.paired (reader meaning)) o obs :=
  fun exists_ => frozen_no_halt (((NativeHaltCriterion.reference_iff raw obs).mp exists_).frozen closed normalized)

theorem no_implementation_for_reader (obs : ReferenceObservation) (B : Implementation L M)
    (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    ¬ ∃ o, Represents (reader meaning) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader meaning)) o B I phys F obs := by
  intro h
  exact frozen_no_halt (((NativeHaltCriterion.implementation_iff raw obs B I phys F).mp h).1.frozen closed normalized)

end S8S10.PortOrigin.BodyReferenceLimits
