import S8S10.FirstCommHistory
import S8S10.FirstCommBoundary
import S8S10.IntervalRoot
import S8S10.PostCommAnnihilation

namespace S8S10.PortOrigin.FirstCommReadback

open GroupedRequestMachine (init erase)
open GroupedReferenceProjection (Framed)
open SoleFanAncestry (ancestor separate)
open FirstCommBoundary (Key seed encode)

/-- Decode the original fork and the role of the live pre-COMM occurrence
    solely from the native history ending immediately before the meeting. -/
def prior (r : RefState) (n : Nat) : Option (SourceForkRequests.Request × Bool) :=
  (ancestor r.past n).bind fun i =>
    ((SourcePlacementRecovery.fork? r i).bind SourceForkRequests.fromOrigin).map fun q =>
      (q,BeforeFirstMeeting.front r.past n)

/-- Recover the unique COMM from the supplied reference state. A surviving
    fan can be traced through ANN and sole-fan steps on either side of it. -/
def keyAt (r : RefState) (n : Nat) : Option Key := do
  let s ← FirstCommHistory.locate r.past
  SoleFanSuffix.keys (seed (prior ⟨s.meeting.before,s.earlier⟩) s.meeting) s.later n

abbrev atFuel (r : RefState) (k : Nat) :=
  LineageRootObservation.read r.net (keyAt r) k ⟨[],fun _ => [],.pin 0⟩

private theorem initial_net (run : Schedule.Trace Framed fs g h) (past : List Frame) :
    (RefState.mk (erase h) (fs.reverse ++ past)).initialNet = (RefState.mk (erase g) past).initialNet := by
  induction run generalizing past with
  | nil => rfl
  | @cons start f _ _ _ edge _ ih =>
    have frame : f.before = erase start := by cases edge; rfl
    rw [List.reverse_cons,List.append_assoc]
    exact (ih (f :: past)).trans (by simp [RefState.initialNet,frame])

theorem compiled_fork (closed : t.Closed) (run : Schedule.Trace Framed fs (init A t) g) (n : Nat) :
    SourcePlacementRecovery.fork? ⟨erase g,fs.reverse⟩ n = Compiler.CompiledForks.rootLookup A t n := by
  let r := RefState.mk (erase g) fs.reverse
  have initial : r.initialNet = (refInit A t).initialNet := by
    simpa [r,refInit,init,GroupedRequestMachine.erase_decorate] using initial_net run []
  have start : Schedule.Steps (RefStep (fun _ _ _ => false)) 0 (refInit A t) (refInit A t) := .nil
  change SourcePlacementRecovery.fork? r n = _
  simpa only [SourcePlacementRecovery.fork?,RefState.source?,SourcePlacementRecovery.placement,initial] using
    (SourcePlacementRecovery.fork_of_steps closed start n)

theorem recover (closed : t.Closed) (run : Schedule.Trace Framed fs (init A t) g) :
    prior ⟨erase g,fs.reverse⟩ = BeforeFirstMeeting.source? A t fs.reverse := by
  funext n
  simp only [prior,BeforeFirstMeeting.source?,compiled_fork closed run,SourceForkRequests.lookup]

theorem keys_after_ann (before : BeforeFirstMeeting.noComm past = true) (comm : f.action = actionOf .dupPos .dupNeg false)
    (after_ : BeforeFirstMeeting.noComm later = true) :
    keyAt ⟨net,later ++ f :: past⟩ =
      SoleFanSuffix.keys (seed (prior ⟨f.before,past⟩) f) later := by
  funext n
  simp [keyAt,FirstCommHistory.locate_single_comm before comm after_]

theorem keys_after (before : separate past = true) (comm : f.action = actionOf .dupPos .dupNeg false)
    (after_ : separate later = true) :
    keyAt ⟨net,later ++ f :: past⟩ =
      SoleFanSuffix.keys (seed (prior ⟨f.before,past⟩) f) later :=
  keys_after_ann (BeforeFirstMeeting.noComm_of_separate before) comm (BeforeFirstMeeting.noComm_of_separate after_)

theorem cursor_read_through_ann (closed : t.Closed) (pre : Schedule.Trace Framed fs (init A t) g)
    (before : BeforeFirstMeeting.noComm fs.reverse = true) (step : Framed g f u)
    (comm : f.action = actionOf .dupPos .dupNeg false) (post : Schedule.Trace Framed hs u h)
    (after_ : BeforeFirstMeeting.noComm hs.reverse = true) (fuel : Nat) (env : List Nat) (sink : Endpoint) :
    LineageRootObservation.read (erase h) (keyAt ⟨erase h,hs.reverse ++ f :: fs.reverse⟩) fuel
        ⟨env,fun _ => [],sink⟩ = GroupedStackOrder.keyedRead h fuel env (fun _ => []) sink := by
  have frame : f.before = erase g := by cases step; rfl
  have ids := SoleFanTraceProjection.nodeIds (pre.append (.cons step .nil))
  rw [keys_after_ann before comm after_,frame,recover closed pre]
  exact PostCommAnnihilation.cursor_read post after_ ids (FirstCommBoundary.seed_agrees_before_comm pre before step comm)
    FirstCommBoundary.encode_injective fuel env sink

theorem cursor_read (closed : t.Closed) (pre : Schedule.Trace Framed fs (init A t) g)
    (before : BeforeFirstMeeting.noComm fs.reverse = true) (step : Framed g f u)
    (comm : f.action = actionOf .dupPos .dupNeg false) (post : Schedule.Trace Framed hs u h)
    (after_ : separate hs.reverse = true) (fuel : Nat) (env : List Nat) (sink : Endpoint) :
    LineageRootObservation.read (erase h) (keyAt ⟨erase h,hs.reverse ++ f :: fs.reverse⟩) fuel
        ⟨env,fun _ => [],sink⟩ = GroupedStackOrder.keyedRead h fuel env (fun _ => []) sink :=
  cursor_read_through_ann closed pre before step comm post (BeforeFirstMeeting.noComm_of_separate after_) fuel env sink

theorem finite_read_through_ann (closed : t.Closed) (pre : Schedule.Trace Framed fs (init A t) g)
    (before : BeforeFirstMeeting.noComm fs.reverse = true) (step : Framed g f u)
    (comm : f.action = actionOf .dupPos .dupNeg false) (post : Schedule.Trace Framed hs u h)
    (after_ : BeforeFirstMeeting.noComm hs.reverse = true) (fuel : Nat) :
    atFuel ⟨erase h,hs.reverse ++ f :: fs.reverse⟩ fuel = GroupedKeyedObservation.atFuel (graphOf h) fuel := by
  have all := pre.append (.cons step post)
  rw [GroupedKeyedObservation.representative h (SoleFanTraceProjection.nodeIds all)]
  exact cursor_read_through_ann closed pre before step comm post after_ fuel [] (.pin 0)

theorem finite_read_before_comm (closed : t.Closed) (pre : Schedule.Trace Framed fs (init A t) g)
    (before : BeforeFirstMeeting.noComm fs.reverse = true) (step : Framed g f u)
    (comm : f.action = actionOf .dupPos .dupNeg false) (post : Schedule.Trace Framed hs u h)
    (after_ : separate hs.reverse = true) (fuel : Nat) :
    atFuel ⟨erase h,hs.reverse ++ f :: fs.reverse⟩ fuel = GroupedKeyedObservation.atFuel (graphOf h) fuel :=
  finite_read_through_ann closed pre before step comm post (BeforeFirstMeeting.noComm_of_separate after_) fuel

theorem finite_read (closed : t.Closed) (pre : Schedule.Trace Framed fs (init A t) g)
    (before : separate fs.reverse = true) (step : Framed g f u)
    (comm : f.action = actionOf .dupPos .dupNeg false) (post : Schedule.Trace Framed hs u h)
    (after_ : separate hs.reverse = true) (fuel : Nat) :
    atFuel ⟨erase h,hs.reverse ++ f :: fs.reverse⟩ fuel = GroupedKeyedObservation.atFuel (graphOf h) fuel :=
  finite_read_before_comm closed pre (BeforeFirstMeeting.noComm_of_separate before) step comm post after_ fuel

/-- Whole retained-root observations agree also on nonterminal prefixes. -/
theorem agreement_through_ann (closed : t.Closed) (pre : Schedule.Trace Framed fs (init A t) g)
    (before : BeforeFirstMeeting.noComm fs.reverse = true) (step : Framed g f u)
    (comm : f.action = actionOf .dupPos .dupNeg false)
    (post : Schedule.Trace Framed hs u h) (after_ : BeforeFirstMeeting.noComm hs.reverse = true) (v : Term) :
    RetainedRoot.physical (graphOf h) v ↔
      (IntervalRoot.reference keyAt).denotes ⟨erase h,hs.reverse ++ f :: fs.reverse⟩ v := by
  change RetainedRoot.atRoot (graphOf (erase h)) _ v ↔ RetainedRoot.atRoot (graphOf (erase h)) _ v
  cases res : Readback.graphRoot? (graphOf (erase h)) with
  | some => simp [RetainedRoot.atRoot,res]
  | none =>
    have split : separate (hs.reverse ++ f :: fs.reverse) = false := by simp [separate,comm,actionOf]
    simp only [RetainedRoot.atRoot,res,IntervalRoot.shared,split,Bool.false_eq_true,if_false]
    change (∃ k, GroupedKeyedObservation.atFuel (graphOf h) k = some v) ↔
      ∃ k, atFuel ⟨erase h,hs.reverse ++ f :: fs.reverse⟩ k = some v
    simp only [finite_read_through_ann closed pre before step comm post after_]

theorem agreement_before_comm (closed : t.Closed) (pre : Schedule.Trace Framed fs (init A t) g)
    (before : BeforeFirstMeeting.noComm fs.reverse = true) (step : Framed g f u)
    (comm : f.action = actionOf .dupPos .dupNeg false)
    (post : Schedule.Trace Framed hs u h) (after_ : separate hs.reverse = true) (v : Term) :
    RetainedRoot.physical (graphOf h) v ↔
      (IntervalRoot.reference keyAt).denotes ⟨erase h,hs.reverse ++ f :: fs.reverse⟩ v :=
  agreement_through_ann closed pre before step comm post (BeforeFirstMeeting.noComm_of_separate after_) v

theorem agreement (closed : t.Closed) (pre : Schedule.Trace Framed fs (init A t) g)
    (before : separate fs.reverse = true) (step : Framed g f u) (comm : f.action = actionOf .dupPos .dupNeg false)
    (post : Schedule.Trace Framed hs u h) (after_ : separate hs.reverse = true) (v : Term) :
    RetainedRoot.physical (graphOf h) v ↔
      (IntervalRoot.reference keyAt).denotes ⟨erase h,hs.reverse ++ f :: fs.reverse⟩ v :=
  agreement_before_comm closed pre (BeforeFirstMeeting.noComm_of_separate before) step comm post after_ v

end S8S10.PortOrigin.FirstCommReadback
