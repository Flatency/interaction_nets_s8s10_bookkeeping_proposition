import S8S10.WindowMeetingExamples
import S8S10.RepeatedLocalDecisions
import S8S10.OpenLocalDecision
import S8S10.LocalRequestSimulation

namespace S8S10.PortOrigin.WindowMeetingCommit

open Development (Marked)
open FanResidualReplay (Exchanges Run endpoint residualId)
open Lineage (Input history)
open LocalRequestSimulation (shadow)

/-- Read the observed source table, then commit the corresponding native
    patch at the two specified principals using the local record machine.
    The charge is one structural interaction and zero allocated managers. -/
def Realizes (I : Input) (saved : Option (List Marked)) (t : RefState) (p n : Nat) (d : Bool) : Prop :=
  BindingChoice.select (SourceWindowBinding.probe I saved t p n) = some d ∧
  ∃ rhs, nativeRhs d .dupPos .dupNeg = some rhs ∧
    let f := frameOf (fun _ _ _ => d) t p n .dupPos .dupNeg
    let u : RefState := ⟨contract nativeSignature t.net p n .dupPos .dupNeg rhs,f :: t.past⟩
    Fire LocalRequestMachine.machine (graphOf (shadow I t)) ⟨some f.action,0⟩ (graphOf (shadow I u))

private theorem commit (pre : Schedule.Steps (RefStep o) k ⟨I.net,[]⟩ a)
    (reg : FanNativeWires.Regular a.net) (edits : Exchanges I a xs ws ys)
    (run : Run I a xs l) (live : ActiveAt nativeSignature l.net p n .dupPos .dupNeg)
    (localAnswer : LocalRequestChoice.choose ((history I l.past).lookup p) ((history I l.past).lookup n) = some d)
    (selected : BindingChoice.select (SourceWindowBinding.probe I saved (endpoint I a ys)
      (residualId I a ws p) (residualId I a ws n)) = some d) :
    Realizes I saved (endpoint I a ys) (residualId I a ws p) (residualId I a ws n) d := by
  have pair := FanResidualReplay.finite_exchange_pair pre reg edits run live
  have right := (FanResidualReplay.finite_exchange pre reg edits run).1
  obtain ⟨_,full⟩ := join_reference_runs pre right.actual
  obtain ⟨rhs,patch⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl d)
  have fired := RefFire.fire (oracle := fun _ _ _ => d) pair.active patch
  refine ⟨selected,rhs,patch,LocalRequestSimulation.simulate (Lineage.supported_reachable full) fired ?_⟩
  intro c bit
  change some d = some c at bit
  cases bit
  exact pair.positive ▸ pair.negative ▸ localAnswer

theorem repeated_commit (rows : List Development.Row)
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial a) (reg : FanNativeWires.Regular a.net)
    (edits : Exchanges { RepeatedEveryPrefix.sourceInput with rows } a xs ws ys)
    (run : Run { RepeatedEveryPrefix.sourceInput with rows } a xs l)
    (exposed : RepeatedRecognition.Exposes l p n call) (seen : RepeatedHistoryMeeting.Seen moves call part) :
    let I := { RepeatedEveryPrefix.sourceInput with rows }
    Realizes I (some [part]) (endpoint I a ys) (residualId I a ws p) (residualId I a ws n) true := by
  obtain ⟨_,full⟩ := join_reference_runs pre run.actual
  have known := HistoryOracle.query_at_repeated full exposed
  have same := RepeatedLocalDecisions.choose_of_query full known
  exact commit pre reg edits run exposed.1 (by simpa only [Lineage.history_change_rows] using same)
    (WindowMeetingExamples.repeated_exchange rows pre reg edits run exposed seen seen).choices.2

theorem open_commit (rows : List Development.Row)
    (pre : Schedule.Steps (RefStep o) k Trace.openStart a) (reg : FanNativeWires.Regular a.net)
    (edits : Exchanges { OpenFrontPorts.input with rows } a xs ws ys)
    (run : Run { OpenFrontPorts.input with rows } a xs l)
    (first : Trace.NoEarlierFan l) (live : ActiveAt nativeSignature l.net p n .dupPos .dupNeg)
    (seen : OpenLocalHistory.Exposes moves) :
    let I := { OpenFrontPorts.input with rows }
    Realizes I (WindowMeetingExamples.openWindows moves) (endpoint I a ys)
      (residualId I a ws p) (residualId I a ws n) false := by
  obtain ⟨_,full⟩ := join_reference_runs pre run.actual
  have same := (OpenLocalDecision.agrees full first live).trans (HistoryOracle.query_at_open full first live)
  exact commit pre reg edits run live (by simpa only [Lineage.history_change_rows] using same)
    (WindowMeetingExamples.open_exchange rows pre reg edits run first live seen seen).choices.2

end S8S10.PortOrigin.WindowMeetingCommit
