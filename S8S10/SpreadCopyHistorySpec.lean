import S8S10.SpreadCopySourceOracle
import S8S10.SpreadCopyCompletion

namespace S8S10.PortOrigin.SpreadCopyDevelopment

def oracle (observe : SpreadCopyMeeting.Site → Probe) (fallback : Oracle) : Oracle :=
  fun r p n => (queryWith observe r p n).getD (fallback r p n)

theorem crossing (ct : t.Closed)
    (pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) k (refInit A t) r)
    (hit : SpreadCopyMeeting.locate r p n = some m) (observe : SpreadCopyMeeting.Site → Probe) :
    NestedSpreadReplay.Crosses r p n true (oracle observe) :=
  NestedSpreadReplay.cross_of_answer ct pre (SpreadCopyMeeting.located ct pre hit).2.2.2.1
    (SpreadCopyMeeting.candidate ct pre hit)
    (fun _ => by simp [oracle,query_agrees ct pre observe,SpreadCopyMeeting.answer ct pre hit])

/-- Choosing finite source scripts changes neither the outstanding
    UTLC obligations nor the cost and schedule clauses in the public theorem. -/
theorem reference_meets_iff (observe : SpreadCopyMeeting.Site → Probe)
    (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (outside : NestedSpreadSpec.Outside remaining) :
    let paired := NestedSpreadSpec.extendUsing (queryWith observe) remaining
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend paired))
      (ResidualSourceSpec.reference provide (ForkChainSpec.extend (NestedProjectionSpec.extend paired)))
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ SpreadCopyCompletion.Remaining :=
  (LazyNormalSourceSpec.reference_meets_iff provide ((NestedSpreadSpec.outside_iff_using
    (fun ct pre => query_agrees ct pre observe)).mpr outside)).trans SpreadCopyCompletion.remaining_iff

end S8S10.PortOrigin.SpreadCopyDevelopment
