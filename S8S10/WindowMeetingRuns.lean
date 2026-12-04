import S8S10.WindowMeetingCommit
import S8S10.CopyChainPending

namespace S8S10.PortOrigin.WindowMeetingRuns

open FanResidualReplay (Enabled Exchanges Run Window endpoint)
open Lineage.Orders (Site)
open WindowMeetingCommit (Realizes)
open HistoryOracle.CopyChainWitness (ready terminal pos neg)
open HistoryOracle.CopyChainPending (site)
open RepeatedEveryPrefix (sourceInput)

set_option maxRecDepth 30000
set_option maxHeartbeats 400000

private instance (g : Net Tag) (p n : Nat) (a b : Tag) : Decidable (ActiveAt nativeSignature g p n a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

private theorem two_steps (x : Enabled I a s) (y : Enabled I (s.after I a) t) :
    Run I a [s,t] (t.after I (s.after I a)) := (Run.nil.snoc x).snoc y

private theorem at_endpoint (fire : Realizes I saved t p n d)
    (state : t = u) (positive : p = p') (negative : n = n') : Realizes I saved u p' n' d := by
  cases state
  cases positive
  cases negative
  exact fire

/-- Both calls in the 23-step repeated execution. The transported ANN
    uses the two actual principals of the opposite allocation order. -/
theorem repeated (i : Bool) (seen : RepeatedHistoryMeeting.Seen moves i part) :
    Realizes sourceInput (some [part]) (terminal true) (pos true i) (neg true i) true := by
  let x := site false
  let y := site true
  let w : Window := ⟨[],x,y,[]⟩
  have indep : w.Independent sourceInput ready := by constructor <;> decide +kernel
  have edits : Exchanges sourceInput ready [x,y] [w] [y,x] := .cons indep .nil
  have first : Enabled sourceInput ready x := ⟨(HistoryOracle.CopyChainPending.pending false).active,rfl,.inr rfl⟩
  have second : Enabled sourceInput (x.after sourceInput ready) y := ⟨by decide +kernel,rfl,.inr rfl⟩
  have run : Run sourceInput ready [x,y] (terminal false) := by
    rw [← HistoryOracle.CopyChainPending.endpoint false]
    exact two_steps first second
  have pair : RepeatedRecognition.Exposes (terminal false) (pos false i) (neg false i) i :=
    ⟨HistoryOracle.CopyChainWitness.fronts_active false i,by cases i <;> decide +kernel⟩
  have pre := HistoryOracle.replay_verified HistoryOracle.CopyChainWitness.reachable (fun _ _ _ => false)
  have reg := FanNativeWires.Regular.of_wellFormed
    (show ready.net.WellFormed nativeSignature [.neg] by decide +kernel)
  have endEq : endpoint sourceInput ready [y,x] = terminal true :=
    HistoryOracle.CopyChainPending.endpoint true
  have posEq : FanResidualReplay.residualId sourceInput ready [w] (pos false i) = pos true i := by
    cases i <;> decide +kernel
  have negEq : FanResidualReplay.residualId sourceInput ready [w] (neg false i) = neg true i := by
    cases i <;> decide +kernel
  have fire : Realizes sourceInput (some [part]) (endpoint sourceInput ready [y,x])
      (FanResidualReplay.residualId sourceInput ready [w] (pos false i))
      (FanResidualReplay.residualId sourceInput ready [w] (neg false i)) true :=
    WindowMeetingCommit.repeated_commit (a := ready) (xs := [x,y]) (ys := [y,x]) (ws := [w])
      (l := terminal false) (p := pos false i) (n := neg false i) (call := i) [] pre reg edits run pair seen
  exact at_endpoint fire endEq posEq negEq

private def outer : Site := ⟨7,6,.lam,.dupNeg⟩
private def inner : Site := ⟨12,11,.lam,.dupNeg⟩

private theorem lam_after (I : Lineage.Input) (r : RefState) (p n : Nat) :
    (Site.mk p n .lam .dupNeg).after I r = (Trace.Move.mk p n .lam .dupNeg).fire r := rfl

/-- Swap the two lambda copies in the five-step open execution. The original
    crossing at (18,23) moves to (22,19); either finite source observation
    may already have lost one of its copied lambdas in the final tree. -/
theorem open_crossing (seen : OpenLocalHistory.Exposes moves) :
    Realizes OpenFrontPorts.input (WindowMeetingExamples.openWindows moves)
      (endpoint OpenFrontPorts.input Trace.openBeforeY [inner,outer]) 22 19 false := by
  let I := OpenFrontPorts.input
  let a := Trace.openBeforeY
  let w : Window := ⟨[],outer,inner,[]⟩
  have indep : w.Independent I a := by constructor <;> decide +kernel
  have edits : Exchanges I a [outer,inner] [w] [inner,outer] := .cons indep .nil
  have pre := Trace.script_reachable (fun _ _ _ => false) Trace.openStart
    [⟨1,0,.lapp,.nfrcNeg⟩,⟨2,14,.lam,.app⟩,⟨9,8,.lam,.app⟩] (by decide +kernel)
  have reg := FanNativeWires.Regular.of_wellFormed (show a.net.WellFormed nativeSignature [.neg] by decide +kernel)
  have x : Enabled I a outer := ⟨by decide +kernel,rfl,.inr rfl⟩
  have y : Enabled I (outer.after I a) inner := ⟨by decide +kernel,rfl,.inr rfl⟩
  have run := two_steps x y
  change Run I a [outer,inner] ((Site.mk 12 11 .lam .dupNeg).after I
    ((Site.mk 7 6 .lam .dupNeg).after I a)) at run
  rw [lam_after,lam_after] at run
  have committed := WindowMeetingCommit.open_commit (a := a) (l := Trace.openMeet)
    (p := 18) (n := 23) (xs := [outer,inner]) (ws := [w]) (ys := [inner,outer])
    [] pre reg edits run Trace.open_no_earlier Trace.open_active seen
  have posEq : FanResidualReplay.residualId I a [w] 18 = 22 := by decide +kernel
  have negEq : FanResidualReplay.residualId I a [w] 23 = 19 := by decide +kernel
  exact at_endpoint committed rfl posEq negEq

end S8S10.PortOrigin.WindowMeetingRuns
