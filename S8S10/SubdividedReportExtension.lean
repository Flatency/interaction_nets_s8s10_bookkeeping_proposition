import S8S10.SubdividedSourcePorts
import S8S10.MarkedScheduleCoverage

namespace S8S10.PortOrigin.SubdividedReportExtension

open SubdividedSourcePorts (reader)
open SourceTableSemantics (Fires)

/-- Extend on the physically recognizable failure of the grouped and
    singleton reports. There is no fallback answer for other sites. -/
def Gap (r : RefState) (p n : Nat) : Prop :=
  GroupedIncidenceReport.MissingPin r p n ∧ SpreadCopyMeeting.locate r p n = none ∧ SpreadCopyCrossing.locate r p n = none

theorem Gap.no_old (h : Gap r p n) : ¬ GroupedIncidenceReport.extended t r p n qs tbl := by
  intro old
  obtain ⟨w,u,located,_⟩ := (GroupedIncidenceReport.at_gap h.1).mp old
  simp [GroupedIncidenceReport.Located,h.2.1,h.2.2] at located

def supplemented : SourceTableSemantics.Reader := fun t r p n ps tbl =>
  GroupedIncidenceReport.extended t r p n ps tbl ∨ Gap r p n ∧ reader t r p n ps tbl

theorem at_old (had : GroupedIncidenceReport.extended t r p n qs tbl) :
    supplemented t r p n xs out ↔ GroupedIncidenceReport.extended t r p n xs out :=
  ⟨fun new => new.elim id (fun ⟨h,_⟩ => (h.no_old had).elim),Or.inl⟩

theorem at_gap (h : Gap r p n) : supplemented t r p n ps out ↔ reader t r p n ps out :=
  ⟨fun report_ => report_.elim (fun old => (h.no_old old).elim) And.right,fun more => Or.inr ⟨h,more⟩⟩

theorem old_schedules (covered : SourceDecisionView.Covered GroupedIncidenceReport.extended P) (input : P A t) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires supplemented t) (Fires GroupedIncidenceReport.extended t) :=
  DynamicCopyExtension.conservative_of (old := GroupedIncidenceReport.extended) (more := supplemented)
    (fun h => Or.inl h) (fun witness => (at_old witness).mp) covered input

theorem same_tables {t : Term} (ct : t.Closed) (l : Schedule.Steps (RefStep o) k (refInit A t) r)
    (h : Schedule.Steps (RefStep q) m (refInit A t) z) (live : HistoryOracle.LiveFan r p n)
    (other : HistoryOracle.LiveFan z a b) (same : ProducerBindingTransport.Same r p n z a b) :
    supplemented t r p n = supplemented t z a b := by
  have old := GroupedIncidenceReport.same_tables ct l h live other same
  have new := SubdividedSourcePorts.same_tables l h same
  obtain ⟨meet,cross⟩ := LampingContactTransport.locate ct l h live other same
  obtain ⟨_,px,py⟩ := same
  funext ps xs
  simp only [supplemented,old,new,Gap,meet,cross,GroupedIncidenceReport.MissingPin,DynamicCopyExtension.Missing,
    px,py,RefState.initialNet_of_steps l,RefState.initialNet_of_steps h]

theorem transport {P : SourceDecisionView.Inputs} (closed : ∀ {A t}, P A t → t.Closed) :
    MarkedScheduleCoverage.Transport supplemented P := by
  refine ⟨?_,fun input => same_tables (closed input)⟩
  rintro A t k r p n ps out input pre live (old | ⟨_,k',name,_⟩)
  · exact (MarkedScheduleCoverage.transport closed).named input pre live old
  · simp [name]

theorem keeps_oracle (rep : ReachableSourceReference.Represents GroupedIncidenceReport.extended P o) :
    ReachableSourceReference.Represents supplemented P o := by
  have cover : SourceDecisionView.Covered GroupedIncidenceReport.extended P := fun site =>
    ⟨_,(ReachableSourceReference.represents_iff.mp rep site _).mpr rfl⟩
  intro A t input fs r
  exact (rep input fs r).trans (SourceAllowedRuns.AgreesFrom.traces (old_schedules cover input) .nil).symm

theorem preserves_examples :
    ReachableSourceReference.Represents supplemented OpenMarkedSourceReference.inputs FrontCopyFanHistory.compareRequests ∧
    ReachableSourceReference.Represents supplemented (fun A t => A = RepeatedTrace.placement ∧ t = RepeatedSource.source)
      FrontCopyFanHistory.compareRequests :=
  ⟨keeps_oracle MarkedScheduleCoverage.examples.1,keeps_oracle MarkedScheduleCoverage.examples.2⟩

theorem checked_at {t : Term} (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (read : supplemented t r p n ps out) : LampingMarkedWireCheck.Checked t ps out :=
  read.elim (GroupedIncidenceReport.checked_at ct pre) (fun more => SubdividedSourcePorts.checked ct more.2)

end S8S10.PortOrigin.SubdividedReportExtension
