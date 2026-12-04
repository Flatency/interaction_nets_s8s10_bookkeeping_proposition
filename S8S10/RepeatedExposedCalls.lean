import S8S10.ResidualRequestReadback
import S8S10.SiblingRequests
import S8S10.RepeatedPendingSchedules
import S8S10.RepeatedHistoryMeeting

namespace S8S10.PortOrigin.RepeatedExposedCalls

open GroupedRequestMachine (Node init erase)
open GroupedReferenceProjection (Framed)
open SecondMeetingRuns (after annFrame)
open RepeatedRecognition (birthKey callKey Exposes)
open RepeatedHistoryMeeting (Seen probe)
open RepeatedLocalHistory (occurrence binder)
open Schedule (Trace)

private theorem closed : RepeatedSource.source.Closed :=
  (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)

/-- At any closed compiled input the grouped implementation can fire a
    surviving pair of sibling fronts; its native rule at that pair is ANN. -/
theorem sibling_step (ct : t.Closed) (pre : Trace Framed fs (init A t) g)
    (active : ActiveAt nativeSignature (erase g) p n .dupPos .dupNeg)
    (siblings : SiblingRequests.Siblings p n fs.reverse) :
    (∃ u, Framed g ⟨erase g,p,n,actionOf .dupPos .dupNeg true⟩ u) ∧
    ∀ {f u}, Framed g f u → f.positiveId = p → f.negativeId = n → f.action = actionOf .dupPos .dupNeg true := by
  let r : RefState := ⟨erase g,fs.reverse⟩
  have reach := (ResidualRequestReadback.native_frames ct pre).steps
  have ans := SiblingRequests.candidate_ann ct reach active siblings
  let o := ResidualRequests.compareRequests
  let frame := frameOf o r p n .dupPos .dupNeg
  obtain ⟨rhs,rhs_eq⟩ := Option.isSome_iff_exists.mp
    (nativeRhs_total .dupPos .dupNeg rfl rfl (o r p n))
  have fire := RefFire.fire (oracle := o) (r := r) active rhs_eq
  have answers : GroupedReferenceReplay.FanAnswer o r g frame := by
    intro _ _ x y live
    exact ResidualRequestAlignment.decision ct pre live
  obtain ⟨u,edge,_⟩ := GroupedReferenceReplay.replay_step fire answers
  have act : frame.action = actionOf .dupPos .dupNeg true := congrArg (actionOf .dupPos .dupNeg) ans
  refine ⟨⟨u,by simpa only [frameOf,o,r,ans] using edge⟩,?_⟩
  intro f v other hp hn
  have wf := WaitingFanCoverage.framed_wf pre (GroupedRequestMachine.implementation.initialWF A t ct)
  obtain ⟨a,b,k,pair,rule,commit⟩ := NextMeetingDecision.lookup edge
  obtain ⟨a',b',k',pair',rule',commit'⟩ := NextMeetingDecision.lookup other
  rw [hp,hn] at pair'
  obtain ⟨l,rn⟩ := NextMeetingDecision.labels wf pair' pair
  rw [l,rn,rule] at rule'
  cases Option.some.inj rule'
  exact (Option.some.inj (commit'.symm.trans commit)).trans act

/-- This applies to any actual grouped-machine prefix of the example.
    Native reachability is used only to invoke the oracle-independent source
    history theorem. In particular previous fan choices are unrestricted. -/
theorem bindings (pre : Trace Framed fs (init RepeatedTrace.placement RepeatedSource.source) g)
    (pair : Exposes ⟨erase g,fs.reverse⟩ p n call) (seen : Seen moves call part) :
    (∀ i j, probe part ⟨erase g,fs.reverse⟩ p n i j =
      some (if i == j then [(occurrence j,binder i)] else [])) ∧
    (∀ d, PreservesBinding (RepeatedHistoryMeeting.binding part ⟨erase g,fs.reverse⟩ p n) d ↔ d = true) := by
  have reach := (ResidualRequestReadback.native_frames closed pre).steps
  exact ⟨RepeatedHistoryMeeting.physical_wires reach pair seen,RepeatedHistoryMeeting.requires_ann reach pair seen⟩

abbrev start (alt : Bool) := after alt true .outerIdentity
private def frames (alt : Bool) := (FirstCommSeed.state alt).past.reverse ++
  (FirstCommSeed.suffix alt ++ [annFrame alt true .outerIdentity])
def past (alt : Bool) := (frames alt).reverse
def pos (call : Bool) : Nat := if call then 60 else 68

theorem physical (alt : Bool) :
    Trace Framed (frames alt) (init RepeatedTrace.placement RepeatedSource.source) (start alt) :=
  (FirstCommSeed.physical alt).append ((FirstCommSeed.both_spreads alt).1.append
    (.cons (SecondMeetingRuns.selected alt true .outerIdentity) .nil))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem births (alt left right : Bool) :
    birthKey (past alt) (pos left) (pos right + 1) =
      (if left = right then some (callKey left) else none) := by
  cases alt <;> cases left <;> cases right <;> decide +kernel

theorem exposed (alt call : Bool) :
    Exposes ⟨erase (start alt),past alt⟩ (pos call) (pos call + 1) call :=
  ⟨(SecondMeetingRuns.dynamic_pair_exposed alt call).2,by simpa using births alt call call⟩

theorem cells (alt call : Bool) (seen : Seen moves call part) :
    ∀ i j, probe part ⟨erase (start alt),past alt⟩ (pos call) (pos call + 1) i j =
      some (if i == j then [(occurrence j,binder i)] else []) :=
  (bindings (physical alt) (exposed alt call) seen).1

/-- The lambda binding table determines the replay oracle at a recognized
    call. A missing observation is left to the supplied fallback. -/
def sourceOracle (part : Development.Marked) (fallback : Oracle) : Oracle := fun r p n =>
  (BindingChoice.select (probe part r p n)).getD (fallback r p n)

/-- Cross the recognized call on any actual prefix (including prefixes
    containing further COMM steps), then follow any finite fan-free delay. -/
theorem after_call (pre : Trace Framed fs (init RepeatedTrace.placement RepeatedSource.source) g)
    (edge : Framed g f u) (pair : Exposes ⟨erase g,fs.reverse⟩ f.positiveId f.negativeId call)
    (seen : Seen moves call part) (fallback : Oracle) (tail : Trace Framed hs u h)
    (off : SoleFanAncestry.separate hs = true) :
    let r : RefState := ⟨erase h,hs.reverse ++ f :: fs.reverse⟩
    f.action = actionOf .dupPos .dupNeg true ∧
    Trace (RefFire (sourceOracle part fallback)) (f :: hs) ⟨erase g,fs.reverse⟩ r ∧
    (∀ k, ResidualRequestReadback.atFuel r k = GroupedKeyedObservation.atFuel (graphOf h) k) ∧
    ∀ v, RetainedRoot.physical (graphOf h) v ↔ ResidualRequestReadback.observation.denotes r v := by
  have patch := (sibling_step closed pre pair.1 (SiblingRequests.of_birthKey pair.2)).2 edge rfl rfl
  have data := (bindings pre pair seen).1
  have selected := (BindingChoice.select_eq_some_iff ..).mpr
    (RepeatedEarlyMeetings.diagonal (w := fun i j => (occurrence j,binder i)) data)
  have bef : f.before = erase g := by cases edge; rfl
  have crossing := GroupedReferenceProjection.reflect_step (past := fs.reverse) (o := sourceOracle part fallback)
    edge (by intro _ _; simp [bef,patch,actionOf,sourceOracle,selected])
  have later := FirstCommPhysicalPrefixes.native tail off (sourceOracle part fallback) (f :: fs.reverse)
  have all := pre.append (.cons edge tail)
  exact ⟨patch,.cons crossing later,fun k => by simpa using ResidualRequestReadback.finite_read closed all k,
    fun v => by simpa using ResidualRequestReadback.agreement closed all v⟩

end S8S10.PortOrigin.RepeatedExposedCalls
