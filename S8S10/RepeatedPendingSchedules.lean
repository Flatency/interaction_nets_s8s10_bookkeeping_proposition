import S8S10.RepeatedPendingSites

namespace S8S10.PortOrigin.RepeatedPendingSites

open SecondMeetingBinding (Site)
open GroupedRequestMachine (Node Record erase)
open GroupedReferenceProjection (Framed)
open FirstCommSeed (raw state)
open Schedule (Trace)

/-- Only the redex occurrences are prescribed. The distinguished frames
    do not constrain the choice of patch. -/
inductive Follows (alt : Bool) : List Site → List Frame → Prop where
  | done : Follows alt [] []
  | quiet : f.action.pairing = none → Follows alt order fs → Follows alt order (f :: fs)
  | site : f.positiveId = s.pos alt → f.negativeId = s.neg alt →
      Follows alt order fs → Follows alt (s :: order) (f :: fs)

/-- Independent evidence at every crossing, using its own pre-state. -/
def Checked (moves : List Source.Addr) (past : List Frame) : List Frame → Prop
  | [] => True
  | f :: fs =>
      (f.action.pairing = none ∨ ∃ s : Site,
        locate past f.positiveId f.negativeId = some s ∧ f.action = actionOf .dupPos .dupNeg true ∧
        ∀ i j, s.probe moves ⟨f.before,past⟩ f.positiveId f.negativeId i j =
          some (if i == j then [s.expected i] else [])) ∧ Checked moves (f :: past) fs

private theorem after_hit (h : Pending alt s g past) (edge : Framed g f u)
    (wf : g.WellFormed (cellSignature Record Empty) [.neg])
    (p : f.positiveId = s.pos alt) (n : f.negativeId = s.neg alt) (seen : s.Seen moves) :
    RefFire (oracle moves fallback) ⟨erase g,past⟩ f ⟨erase u,f :: past⟩ := by
  apply GroupedReferenceProjection.reflect_step edge
  intro _ _
  have before : f.before = erase g := by cases edge; rfl
  rw [before,h.patch edge wf p n,p,n,h.answer seen]
  rfl

private theorem after_quiet (edge : Framed g f u) (off : f.action.pairing = none) :
    RefFire o ⟨erase g,past⟩ f ⟨erase u,f :: past⟩ := by
  have replay := FirstCommPhysicalPrefixes.native (.cons edge .nil)
    (by simp [SoleFanAncestry.separate,off]) o past
  cases replay with
  | cons one tail => cases tail; exact one

private theorem replay (script : Follows alt order fs) (real : Trace Framed fs g u)
    (wf : g.WellFormed (cellSignature Record Empty) [.neg]) (once : order.Nodup)
    (ready : ∀ s ∈ order, Pending alt s g past) (seen : ∀ s ∈ order, s.Seen moves) :
    Trace (RefFire (oracle moves fallback)) fs ⟨erase g,past⟩ ⟨erase u,fs.reverse ++ past⟩ ∧
      Checked moves past fs ∧ BeforeFirstMeeting.noComm fs = true := by
  induction script generalizing g past with
  | done => cases real; exact ⟨.nil,trivial,rfl⟩
  | quiet off _ ih =>
    cases real with
    | cons edge tail =>
      have ref := after_quiet (past := past) (o := oracle moves fallback) edge off
      obtain ⟨path,cells,clean⟩ := ih tail (WaitingFanCoverage.framed_wf (.cons edge .nil) wf) once
        (fun s hs => (ready s hs).keep edge ref ((ready s hs).quiet_apart edge wf off)) seen
      exact ⟨by simpa using Trace.cons ref path,⟨.inl off,cells⟩,
        by simpa [BeforeFirstMeeting.noComm,off] using clean⟩
  | @site order fs s f p n _ ih =>
    cases real with
    | cons edge tail =>
      have h := ready s (.head _)
      have saw := seen s (.head _)
      have ref := after_hit (fallback := fallback) h edge wf p n saw
      obtain ⟨absent,distinct⟩ := List.nodup_cons.mp once
      obtain ⟨path,cells,clean⟩ := ih tail (WaitingFanCoverage.framed_wf (.cons edge .nil) wf) distinct
        (fun t ht => (ready t (.tail _ ht)).keep edge ref (by
          rw [p,n]; exact apart_sites alt (fun eq => absent (eq ▸ ht))))
        (fun t ht => seen t (.tail _ ht))
      have before : f.before = erase g := by cases edge; rfl
      have patch := h.patch edge wf p n
      refine ⟨by simpa using Trace.cons ref path,⟨.inr ⟨s,?_,patch,?_⟩,cells⟩,?_⟩
      · simpa [p,n] using h.located
      · intro i j
        rw [p,n,before]
        exact SecondMeetingBinding.four_cells h.source saw i j
      · simpa [BeforeFirstMeeting.noComm,patch,actionOf] using clean

/-- Every ordering of distinct pending sites is physically executable. -/
private theorem execute (order : List Site) (once : order.Nodup)
    (wf : g.WellFormed (cellSignature Record Empty) [.neg])
    (ready : ∀ s ∈ order, Pending alt s g past) :
    ∃ fs u, Trace Framed fs g u ∧ Follows alt order fs ∧ fs.length = order.length := by
  induction order generalizing g past with
  | nil => exact ⟨[],g,.nil,.done,rfl⟩
  | cons s order ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp once
    have current := ready s (.head _)
    obtain ⟨v,edge⟩ := current.fire
    have ref := after_hit (fallback := fun _ _ _ => false) current edge wf rfl rfl s.defaultSeen
    obtain ⟨fs,u,path,script,len⟩ := ih distinct (WaitingFanCoverage.framed_wf (.cons edge .nil) wf)
      (fun t ht => (ready t (.tail _ ht)).keep edge ref (apart_sites alt (fun eq => absent (eq ▸ ht))))
    exact ⟨_,u,.cons edge path,.site rfl rfl script,by simp [len]⟩

theorem any_order (alt : Bool) (order : List Site) (once : order.Nodup) :
    ∃ fs u, Trace Framed fs (raw alt) u ∧ Follows alt order fs ∧ fs.length = order.length :=
  execute order once (NextMeetingDecision.start_wf alt) (fun s _ => initial alt s)

/-- A single source oracle follows any interleaving of these meetings.
    No normal-form or halting hypothesis enters either observation. -/
theorem readback (alt : Bool) (real : Trace Framed fs (raw alt) u) (script : Follows alt order fs)
    (once : order.Nodup) (seen : ∀ s ∈ order, s.Seen moves) (fallback : Oracle) :
    let r : RefState := ⟨erase u,fs.reverse ++ (state alt).past⟩
    Trace (RefFire (oracle moves fallback)) fs (state alt) r ∧ Checked moves (state alt).past fs ∧
    (∀ k, FirstCommReadback.atFuel r k = GroupedKeyedObservation.atFuel (graphOf u) k) ∧
    (∀ v, RetainedRoot.physical (graphOf u) v ↔ (IntervalRoot.reference FirstCommReadback.keyAt).denotes r v) := by
  obtain ⟨path,cells,clean⟩ := replay (fallback := fallback) script real (NextMeetingDecision.start_wf alt)
    once (fun s _ => initial alt s) seen
  obtain ⟨old,_,pre,off,comm,hist⟩ := FirstCommSeed.physical_comm alt
  have closed : RepeatedSource.source.Closed :=
    (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
  have same : (state alt).past = HistoryOracle.RepeatedBinderRuns.commFrame alt :: old.reverse := by rw [hist]; rfl
  have after_ : BeforeFirstMeeting.noComm fs.reverse = true := by simpa [BeforeFirstMeeting.noComm] using clean
  refine ⟨by simpa [FirstCommSeed.erase_raw] using path,cells,?_,?_⟩
  · intro k
    simpa only [same] using FirstCommReadback.finite_read_through_ann closed pre
      (BeforeFirstMeeting.noComm_of_separate off) comm rfl real after_ k
  · intro v
    simpa only [same] using FirstCommReadback.agreement_through_ann closed pre
      (BeforeFirstMeeting.noComm_of_separate off) comm rfl real after_ v

end S8S10.PortOrigin.RepeatedPendingSites
