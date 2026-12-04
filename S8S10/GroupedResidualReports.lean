import S8S10.GroupedResidualPins
import S8S10.GroupedResidualSource
import S8S10.GroupedResidualCertificate

namespace S8S10.PortOrigin.GroupedResidualReports

open GroupedResidualPins (Pins decode)
open GroupedResidualSource (cells rowTicket colTicket)
open GroupedSelfLive (src place)
open GroupedSelfConsequences (seed)
open FiniteSourceHistory (initial run)
open SourceReportSchedules (Reports Selects reader)
open PositiveReportSupport (confirmed)
open BindingChoice (binding)
open GroupedSelfBlocked (pair)
open Development (Marked Mark)

/-- A reusable source report at a COMM output. All four ports must be
    locatable in one actual snapshot. No commitment is read from this meeting. -/
def reports : Reports := fun t g k ps w => ∃ pins s, GroupedResidualPins.decode g k = some pins ∧
  run (initial t) ps = some s ∧ w = cells s pins.positive.get pins.negative.get ∧
  ∀ i j, (w i j).isSome = true

abbrev raw := DescendantWindowSpec.add LocalCutHistory.combined reports
abbrev interpretation := confirmed raw

theorem row_marks (b : Bool) : (GroupedResidualPins.examplePins b).positive.get = rowTicket := by
  funext i; cases i <;> rfl

theorem col_marks (b : Bool) : (GroupedResidualPins.examplePins b).negative.get = colTicket b := by
  funext j; cases b <;> cases j <;> rfl

/-- At these two native producer pairs the source relation depends only on
    the surviving marked lambda bodies and their lexical wires. -/
theorem at_pair (b : Bool) : raw src seed.net (pair b) ps w ↔
    ∃ s, run (initial src) ps = some s ∧ w = cells s rowTicket (colTicket b) ∧ ∀ i j, (w i j).isSome = true := by
  constructor
  · rintro (old | ⟨pins,s,found,ran,tab,all_⟩)
    · exact (ConfirmedCoverageGap.no_raw b _ _ old).elim
    · have eq := Option.some.inj (found.symm.trans (GroupedResidualPins.at_pair b))
      subst pins
      exact ⟨s,ran,by simpa only [row_marks,col_marks] using tab,all_⟩
  · rintro ⟨s,ran,wires,all_⟩
    exact .inr ⟨_,s,GroupedResidualPins.at_pair b,ran,by simpa only [row_marks,col_marks] using wires,all_⟩

theorem diagonal (b : Bool) (rd : raw src seed.net (pair b) ps w) (yes : binding w i j) : i = j := by
  obtain ⟨s,ran,rfl,_⟩ := (at_pair b).mp rd
  exact Classical.byContradiction fun ne => GroupedResidualSource.off b ran ne yes

def completeTable (b : Bool) := cells GroupedResidualSource.snapshot rowTicket (colTicket b)

theorem observed (b : Bool) (ran : run (initial src) ps = some GroupedResidualSource.snapshot) :
    raw src seed.net (pair b) ps (completeTable b) :=
  (at_pair b).mpr ⟨_,ran,rfl,fun i j => by rw [completeTable,GroupedResidualSource.full]; rfl⟩

/-- The same literal four-port table survives confirmation along either order
    of opening the gated subterms. Off-diagonal exclusion quantifies all runs. -/
theorem recorded (b : Bool) (ran : run (initial src) ps = some GroupedResidualSource.snapshot) :
    interpretation src seed.net (pair b) ps (completeTable b) := by
  refine ⟨observed b ran,fun ys w rd i j yes => ?_⟩
  obtain rfl := diagonal b rd yes
  simp [completeTable,BindingChoice.binding,GroupedResidualSource.full]

theorem two_orders (b : Bool) :
    interpretation src seed.net (pair b) (GroupedSelfLive.script false) (completeTable b) ∧
    interpretation src seed.net (pair b) GroupedResidualSource.alternate (completeTable b) :=
  ⟨recorded b GroupedResidualSource.ran,recorded b GroupedResidualSource.alternate_ran⟩

theorem residual_choice (b : Bool) : Selects interpretation src seed.net (pair b) d ↔ d = true := by
  have yes : Selects interpretation src seed.net (pair b) true :=
    ⟨_,_,(two_orders b).1,GroupedResidualSource.selected b⟩
  exact ⟨fun h => PositiveReportSupport.consistent raw h yes,fun eq => eq ▸ yes⟩

/-- The old four-positive report still witnesses the initial COMM. Adding
    positive evidence cannot invalidate a complete four-positive report. -/
theorem first_choice : Selects interpretation src seed.net GroupedSelfLive.pair d ↔ d = false := by
  have earlier := (SharedInputGraphSpec.named _ GroupedSelfLive.named).mp (ConfirmedMeetingChecks.grouped.mpr rfl)
  rw [RefState.initialNet_of_steps (GroupedSelfLive.reached (fun _ _ _ => false))] at earlier
  obtain ⟨ps,w,seen,select⟩ := PositiveReportSupport.comm_iff.mp earlier
  have yes : Selects interpretation src seed.net GroupedSelfLive.pair false :=
    PositiveReportSupport.comm_iff.mpr ⟨ps,w,Or.inl seen,select⟩
  exact ⟨fun h => PositiveReportSupport.consistent raw h yes,fun eq => eq ▸ yes⟩

theorem certificate : TerminalReportTables.Decisions interpretation place src
    (GroupedSelfConsequences.frames false) (GroupedSelfConsequences.last false) :=
  (GroupedResidualCertificate.certificate_iff _).mpr ⟨fun _ => first_choice,fun b _ => residual_choice b⟩

theorem maximal (path : Schedule.MaximalRun (Schedule.Unlabelled (SourceTableSemantics.Fires (reader interpretation) src)) seed out) :
    ∃ z, out = some (37,z) ∧ Readback.graphRoot? (graphOf z.net) = some GroupedSelfLive.nf ∧
      ∀ v, ResidualRequestReadback.observation.denotes z v ↔ v = GroupedSelfLive.nf :=
  GroupedResidualCertificate.maximal ((GroupedResidualCertificate.certificate_iff _).mp certificate) path

end S8S10.PortOrigin.GroupedResidualReports
