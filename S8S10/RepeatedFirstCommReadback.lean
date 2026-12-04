import S8S10.FirstCommSeed
import S8S10.FirstCommReadback

namespace S8S10.PortOrigin.RepeatedFirstCommReadback

open RepeatedSource (source siteF siteX)
open RepeatedBinderHistory (Exposes)
open HistoryOracle.RepeatedBinderRuns (meeting commFrame)
open GroupedRequestMachine (erase)
open GroupedReferenceProjection (Framed)
open SoleFanAncestry (ancestor separate)
open FirstCommSeed (raw state)

private theorem closed : source.Closed :=
  (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)

/-- Read the call address from the marked binder recovered from both occurrences
    in the source window. Resolve the caller by lexical lookup in the input. -/
def windowKey (moves : List Source.Addr) (call : Bool) : Option FirstCommBoundary.Key := do
  let q ← RepeatedCommSourceKeys.fromHistory moves call
  let [site] := q.binder.copies | none
  let caller ← Source.binderAt source site
  return .copy caller [site] q.binder.origin q.uses.second

private def called (call : Bool) : FirstCommBoundary.Key :=
  .copy RepeatedBinderPorts.fBinder.origin [siteF call] RepeatedBinderPorts.xBinder.origin (siteX true)

theorem window_key (seen : Exposes moves) (call : Bool) :
    windowKey moves call = some (called call) := by
  unfold windowKey
  rw [RepeatedCommSourceKeys.history_request seen]
  cases call <;> rfl

set_option maxRecDepth 100000 in
private theorem boundary_key (alt call : Bool) :
    FirstCommBoundary.seed (FirstCommReadback.prior (meeting alt)) (commFrame alt)
      ((commFrame alt).before.nextId + call.toNat) = some (called call) := by
  cases alt <;> cases call <;> decide +kernel

/-- Identify a residual by the interaction that produced its ancestor and
    the output slot, independently of the physical labels or returned term. -/
theorem residual_key (alt call : Bool) (seen : Exposes moves) (after_ : separate later = true)
    (origin : ancestor later n = some ((commFrame alt).before.nextId + call.toNat)) :
    FirstCommReadback.keyAt ⟨net,later ++ (state alt).past⟩ n = windowKey moves call := by
  obtain ⟨_,_,_,before,_,hist⟩ := FirstCommSeed.physical_comm alt
  rw [hist] at before
  change FirstCommReadback.keyAt ⟨net,later ++ commFrame alt :: (meeting alt).past⟩ n = _
  rw [FirstCommReadback.keys_after before (f := commFrame alt) rfl after_]
  change (ancestor later n).bind _ = _
  rw [origin,window_key seen]
  exact boundary_key alt call

theorem residuals_agree_iff (alt alt' call call' : Bool) (seen : Exposes moves) (seen' : Exposes moves')
    (one : separate later = true) (two : separate later' = true)
    (left : ancestor later n = some ((commFrame alt).before.nextId + call.toNat))
    (right : ancestor later' m = some ((commFrame alt').before.nextId + call'.toNat)) :
    FirstCommReadback.keyAt ⟨net,later ++ (state alt).past⟩ n =
      FirstCommReadback.keyAt ⟨net',later' ++ (state alt').past⟩ m ↔ call = call' := by
  rw [residual_key alt call seen one left,residual_key alt' call' seen' two right,
    window_key seen,window_key seen']
  cases call <;> cases call' <;> decide

theorem finite_read (alt : Bool) (post : Schedule.Trace Framed hs (raw alt) h)
    (after_ : separate hs.reverse = true) (k : Nat) :
    FirstCommReadback.atFuel ⟨erase h,hs.reverse ++ (state alt).past⟩ k =
      GroupedKeyedObservation.atFuel (graphOf h) k := by
  obtain ⟨fs,g,pre,before,step,hist⟩ := FirstCommSeed.physical_comm alt
  have both := FirstCommReadback.finite_read closed pre before step rfl post after_ k
  simpa only [hist] using both

/-- The scheduler may instead supply a legal reference prefix. Reconstruct a
    physical trace at the same principals and prove equality at every fuel. -/
theorem reference_prefix (alt : Bool) (path : Schedule.Trace (RefFire o) hs (state alt) u)
    (after_ : separate hs = true) :
    ∃ h, Schedule.Trace Framed hs (raw alt) h ∧ u = ⟨erase h,hs.reverse ++ (state alt).past⟩ ∧
      ∀ k, FirstCommReadback.atFuel u k = GroupedKeyedObservation.atFuel (graphOf h) k := by
  obtain ⟨h,trace,eq⟩ := FirstCommHistory.replay_suffix path after_ (FirstCommSeed.erase_raw alt).symm
  exact ⟨h,trace,eq,fun k => eq ▸ finite_read alt trace (by simpa [separate] using after_) k⟩

/-- The same reference lookup used by the public root observer resolves a
    variable along actual wires in a common environment of four lambda copies. -/
theorem four_binders (alt call branch : Bool) :
    let g := FirstCommSeed.afterSpreads alt
    let past := (FirstCommSeed.suffix alt).reverse ++ (state alt).past
    let sink := Endpoint.port ((if call then 58 else 66) + branch.toNat) 2
    LineageRootObservation.read (erase g) (FirstCommReadback.keyAt ⟨erase g,past⟩) 15
      ⟨[66,67,58,59],fun _ => [],sink⟩ = some (.var (2 * call.toNat + branch.toNat)) := by
  obtain ⟨_,_,pre,before,step,hist⟩ := FirstCommSeed.physical_comm alt
  obtain ⟨post,_,after_⟩ := FirstCommSeed.both_spreads alt
  have agrees := FirstCommReadback.cursor_read closed pre (BeforeFirstMeeting.noComm_of_separate before)
    step rfl post after_ 15 [66,67,58,59] (.port ((if call then 58 else 66) + branch.toNat) 2)
  simpa only [hist] using agrees.trans (FirstCommSeed.local_bindings alt call branch).2

end S8S10.PortOrigin.RepeatedFirstCommReadback
