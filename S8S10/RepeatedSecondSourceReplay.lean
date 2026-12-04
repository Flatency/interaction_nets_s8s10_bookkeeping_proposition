import S8S10.RepeatedNextMeeting

namespace S8S10.PortOrigin.RepeatedSecondSourceReplay

open Schedule (Trace)
open FirstCommSeed (raw state)
open GroupedReferenceProjection (Framed charge)
open GroupedRequestMachine (erase machine Node)
open SecondMeetingBinding (Site)
open RepeatedNextMeeting (afterDelay endpoint Outcome)
open HistoryOracle (query extend VerifiedFire)
open SoleFanAncestry (separate)

/-- A waiting pair retains its full source labels, including the kind of front. -/
private theorem waiting_labels (path : Trace (RefFire o) fs r u) (off : separate fs = true)
    (wf : r.net.WellFormed nativeSignature boundary) (pair : HistoryOracle.LiveFan r p n) :
    (Lineage.history I u.past).lookup p = (Lineage.history I r.past).lookup p ∧
    (Lineage.history I u.past).lookup n = (Lineage.history I r.past).lookup n := by
  induction path with
  | nil => exact ⟨rfl,rfl⟩
  | @cons r f v restFrames target edge _ ih =>
    obtain ⟨quiet,rest⟩ := Bool.and_eq_true_iff.mp off
    have apart : DisjointPair f.positiveId f.negativeId p n := by
      cases edge with
      | fire active rhs =>
        rcases active.eq_or_disjoint wf pair with ⟨_,_,rfl,rfl⟩ | other
        · contradiction
        · exact other
    have next := ih rest (edge.wellFormed wf) (by cases edge; exact pair.after_disjoint apart)
    exact ⟨next.1.trans (Lineage.history_after_other edge pair.2.1 apart.1 apart.2.1),
      next.2.trans (Lineage.history_after_other edge pair.2.2.1 apart.2.2.1 apart.2.2.2)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem seed_grid (alt use : Bool) :
    RepeatedGridPorts.matchesAt (state alt) ((Site.grid use).pos alt) ((Site.grid use).neg alt) use = true := by
  cases alt <;> cases use <;> decide +kernel

/-- Query the same source oracle that justified the first COMM. Its caller
    supplies the fired principals and obtains the ANN answer at those ports. -/
theorem query_next (alt : Bool) (pre : Trace Framed fs (raw alt) g) (off : separate fs = true)
    (event : Framed g f u) (fan : f.action.pairing.isSome = true) :
    query (afterDelay alt g fs) f.positiveId f.negativeId = some true := by
  obtain ⟨s,pos⟩ := RepeatedNextMeeting.sites alt pre off (WaitingFanCoverage.waiting_of_step event fan)
  obtain ⟨p,n⟩ := Prod.mk.inj pos
  rw [p,n]
  let fallback : Oracle := fun _ _ _ => false
  let o := extend fallback
  have seed := HistoryOracle.replay_verified (HistoryOracle.RepeatedBinderRuns.ninth_comm alt).2.2 fallback
  obtain ⟨_,start,_⟩ := seed.labels
  have path : Trace (RefFire o) fs (state alt) (afterDelay alt g fs) := by
    simpa only [FirstCommSeed.erase_raw] using FirstCommPhysicalPrefixes.native pre off o (state alt).past
  have reach := (start.append path).steps
  have tr := SecondMeetingBinding.tracked alt s path off
  cases s with
  | outerIdentity => exact HistoryOracle.query_at_identity reach tr.active tr.origin
  | grid use =>
    have kept := waiting_labels (I := RepeatedEveryPrefix.sourceInput) path off
      (reference_wellFormed seed RepeatedTrace.wellFormed.1) (SecondMeetingBinding.immediate alt (.grid use)).active
    have orig := RepeatedGridPorts.labels (seed_grid alt use)
    exact HistoryOracle.query_at_grid reach tr.active (RepeatedGridPorts.matches_of_origins tr.active
      (kept.1.trans orig.1) (kept.2.trans orig.2) tr.origin.1 tr.origin.2)

private theorem quiet_verified (path : Trace (RefFire o) fs r u) (off : separate fs = true) :
    Trace VerifiedFire fs r u := by
  induction path with
  | nil => exact .nil
  | cons step _ ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp off
    exact .cons ⟨⟨_,step⟩,fun _ bit => by simp [bit] at one⟩ (ih rest)

private theorem verified_past (path : Trace VerifiedFire fs r u) : u.past = fs.reverse ++ r.past := by
  induction path with
  | nil => rfl
  | cons edge _ ih =>
    obtain ⟨o,fire⟩ := edge.1
    cases fire
    simpa [List.append_assoc] using ih

/-- A partial source reference, with no default fan answer, follows precisely
    the physical frames from compilation through the chosen finite endpoint. -/
theorem verified_interval (alt : Bool) (pre : Trace Framed fs (raw alt) g) (off : separate fs = true)
    (event : Framed g f u) (fan : f.action.pairing.isSome = true)
    (post : Trace Framed hs u h) (later : separate hs = true) :
    Trace VerifiedFire ((state alt).past.reverse ++ (fs ++ f :: hs))
      RepeatedTrace.initial (endpoint alt h fs f hs) := by
  have seed := (HistoryOracle.RepeatedBinderRuns.ninth_comm alt).2.2
  obtain ⟨old,beg,_⟩ := seed.labels
  have hist := verified_past beg
  have eq : (state alt).past.reverse = old := by
    change (state alt).past = old.reverse ++ [] at hist
    simp [hist]
  rw [eq]
  let o := extend (fun _ _ _ => false)
  have left : Trace (RefFire o) fs (state alt) (afterDelay alt g fs) := by
    simpa only [FirstCommSeed.erase_raw] using FirstCommPhysicalPrefixes.native pre off o (state alt).past
  obtain ⟨s,result⟩ := RepeatedNextMeeting.next_meeting alt pre off event fan post later
  have picked := query_next alt pre off event fan
  have before : f.before = erase g := by cases event; rfl
  have sourceBit : o (afterDelay alt g fs) f.positiveId f.negativeId = true := by
    simp [o,extend,picked]
  have edge := GroupedReferenceProjection.reflect_step (past := (afterDelay alt g fs).past) event
    (o := o) (by intro _ _; rw [before,result.patch]; exact congrArg some sourceBit.symm)
  have checked : VerifiedFire _ f _ := ⟨⟨_,edge⟩,fun _ bit => by
    rw [result.patch] at bit
    exact picked.trans bit⟩
  have tail := FirstCommPhysicalPrefixes.native post later o (f :: (afterDelay alt g fs).past)
  exact beg.append ((quiet_verified left off).append (.cons checked (quiet_verified tail later)))

/-- Quotient schedules need only identify a fan interaction by its charge.
    Both crossings are checked in one source relation starting at compilation. -/
theorem from_quotient (alt : Bool) (pre : Trace (Fire machine) cs (graphOf (raw alt)) atPair)
    (before : FirstCommPhysicalPrefixes.NoMeeting cs) (event : Fire machine atPair c afterPair)
    (fan : (c.commit.bind Action.pairing).isSome = true)
    (post : Trace (Fire machine) ds afterPair target) (later : FirstCommPhysicalPrefixes.NoMeeting ds) :
    ∃ g h fs f hs s, graphOf g = atPair ∧ graphOf h = target ∧ cs = fs.map charge ∧
      c = charge f ∧ ds = hs.map charge ∧ Outcome alt g h fs f hs s ∧
      query (afterDelay alt g fs) f.positiveId f.negativeId = some true ∧
      Trace VerifiedFire ((state alt).past.reverse ++ (fs ++ f :: hs)) RepeatedTrace.initial (endpoint alt h fs f hs) := by
  obtain ⟨g,u,h,fs,f,hs,s,delay,here,paid,edge,_,cost,tail,last,charges,result⟩ :=
    RepeatedNextMeeting.from_quotient alt pre before event fan post later
  have off := FirstCommPhysicalPrefixes.separate_of_charges (paid ▸ before)
  have clean := FirstCommPhysicalPrefixes.separate_of_charges (charges ▸ later)
  have pair : f.action.pairing.isSome = true := by rw [result.patch]; rfl
  have early : separate fs = true := by simpa [separate] using off
  exact ⟨g,h,fs,f,hs,s,here,last,paid,cost,charges,result,query_next alt delay early edge pair,
    verified_interval alt delay early edge pair tail (by simpa [separate] using clean)⟩

/-- Fix the source witness and the actual crossing before choosing a suffix.
    The same partial oracle checks the complete trace from compilation on
    every fan-free finite continuation of that physical successor. -/
theorem all_verified_continuations (alt : Bool)
    (pre : Trace (Fire machine) cs (graphOf (raw alt)) atPair)
    (before : FirstCommPhysicalPrefixes.NoMeeting cs) (event : Fire machine atPair c afterPair)
    (fan : (c.commit.bind Action.pairing).isSome = true) :
    ∃ g fs f, ∃ s : Site, cs = fs.map charge ∧ graphOf g = atPair ∧ c = charge f ∧
      s.Origin (afterDelay alt g fs).past f.positiveId f.negativeId ∧
      (∀ moves, s.Seen moves → ∀ i j, s.probe moves (afterDelay alt g fs) f.positiveId f.negativeId i j =
        some (if i == j then [s.expected i] else [])) ∧
      (∀ moves, s.Seen moves → ∀ d, PreservesBinding
        (BindingChoice.binding (s.probe moves (afterDelay alt g fs) f.positiveId f.negativeId)) d ↔ d = true) ∧
      query (afterDelay alt g fs) f.positiveId f.negativeId = some true ∧
      ∀ {ds target}, Trace (Fire machine) ds afterPair target → FirstCommPhysicalPrefixes.NoMeeting ds →
        ∃ hs r, ds = hs.map charge ∧
          Trace VerifiedFire ((state alt).past.reverse ++ (fs ++ f :: hs)) RepeatedTrace.initial r ∧
          (∀ k, FirstCommReadback.atFuel r k = GroupedKeyedObservation.atFuel target k) ∧
          ∀ v, RetainedRoot.physical target v ↔ (IntervalRoot.reference FirstCommReadback.keyAt).denotes r v := by
  obtain ⟨g,fs,f,s,u,delay,paid,here,cross,cost,there,cert,_⟩ :=
    RepeatedNextMeeting.all_continuations alt pre before event fan
  have clean := FirstCommPhysicalPrefixes.separate_of_charges (paid ▸ before)
  have off : separate fs = true := by simpa [separate] using clean
  have pair : f.action.pairing.isSome = true := by rw [cert.patch]; rfl
  refine ⟨g,fs,f,s,paid,here,cost,cert.origin,cert.cells,cert.choice,query_next alt delay off cross pair,?_⟩
  intro ds target suffix quiet
  have closed : RepeatedSource.source.Closed :=
    (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
  obtain ⟨h,hs,last,tail,charges⟩ := FirstCommPhysicalPrefixes.lift_frames closed suffix there
    (((FirstCommSeed.physical alt).append delay).append (.cons cross .nil))
  have later := FirstCommPhysicalPrefixes.separate_of_charges (charges ▸ quiet)
  obtain ⟨fuel,root⟩ := RepeatedNextReadback.read_after alt delay clean cross cert.patch tail later
  exact ⟨hs,endpoint alt h fs f hs,charges,
    verified_interval alt delay off cross pair tail (by simpa [separate] using later),
    last ▸ fuel,last ▸ root⟩

end S8S10.PortOrigin.RepeatedSecondSourceReplay
