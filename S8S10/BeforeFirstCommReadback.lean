import S8S10.FirstCommReadback
import S8S10.IntervalRootAgreement

namespace S8S10.PortOrigin.BeforeFirstCommReadback

open GroupedRequestMachine (init erase)
open GroupedReferenceProjection (Framed)
open BeforeFirstMeeting (noComm)
open FirstCommBoundary (Key encode)

/-- ANN creates no new request. A resident request before the first COMM
    is named by its initial binder and cut, even after many annihilations. -/
def keyAt (r : RefState) (n : Nat) : Option Key :=
  (FirstCommReadback.prior r n).map fun (q,_) => .initial q.owner q.cut

abbrev atFuel (r : RefState) (k : Nat) :=
  LineageRootObservation.read r.net (keyAt r) k ⟨[],fun _ => [],.pin 0⟩

theorem cursor_read (closed : t.Closed) (run : Schedule.Trace Framed fs (init A t) raw)
    (off : noComm fs.reverse = true) (fuel : Nat) (env : List Nat) (sink : Endpoint) :
    LineageRootObservation.read (erase raw) (keyAt ⟨erase raw,fs.reverse⟩) fuel ⟨env,fun _ => [],sink⟩ =
      GroupedStackOrder.keyedRead raw fuel env (fun _ => []) sink := by
  have seed : SoleFanSuffix.SeedAgrees raw (keyAt ⟨erase raw,fs.reverse⟩) encode := by
    intro n tag rec live fan
    obtain ⟨q,found,rep⟩ := BeforeFirstMeeting.agrees_before_comm run off live fan
    simp [keyAt,FirstCommReadback.recover closed run,found,SoleFanPhysical.recordKey,BeforeFirstMeeting.stored rep]
    rfl
  exact SoleFanSuffix.cursor_read (.nil (s := raw)) rfl (SoleFanTraceProjection.nodeIds run)
    seed FirstCommBoundary.encode_injective fuel env sink

theorem finite_read (closed : t.Closed) (run : Schedule.Trace Framed fs (init A t) raw)
    (off : noComm fs.reverse = true) (k : Nat) :
    atFuel ⟨erase raw,fs.reverse⟩ k = GroupedKeyedObservation.atFuel (graphOf raw) k := by
  rw [GroupedKeyedObservation.representative raw (SoleFanTraceProjection.nodeIds run)]
  exact cursor_read closed run off k [] (.pin 0)

theorem agreement (closed : t.Closed) (run : Schedule.Trace Framed fs (init A t) raw)
    (off : noComm fs.reverse = true) (v : Term) :
    RetainedRoot.physical (graphOf raw) v ↔
      (IntervalRoot.reference keyAt).denotes ⟨erase raw,fs.reverse⟩ v := by
  cases sep : SoleFanAncestry.separate fs.reverse with
  | true => exact IntervalRoot.agreement_before_meeting closed run sep v
  | false =>
    change RetainedRoot.atRoot (graphOf (erase raw)) _ _ ↔ RetainedRoot.atRoot (graphOf (erase raw)) _ _
    cases hit : Readback.graphRoot? (graphOf (erase raw)) with
    | some => simp [RetainedRoot.atRoot,hit]
    | none =>
      simp only [RetainedRoot.atRoot,hit,IntervalRoot.shared,sep,Bool.false_eq_true,if_false]
      change (∃ k, GroupedKeyedObservation.atFuel (graphOf raw) k = some v) ↔
        ∃ k, atFuel ⟨erase raw,fs.reverse⟩ k = some v
      simp only [finite_read closed run off]

end S8S10.PortOrigin.BeforeFirstCommReadback
