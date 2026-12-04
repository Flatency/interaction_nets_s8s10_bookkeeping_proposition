import S8S10.FrontCopyRepeatedSchedules
import S8S10.RepeatedSecondSourceReplay
import S8S10.RepeatedNewbornCrossing

namespace S8S10.PortOrigin.RepeatedPostCommSource

open Schedule (Trace)
open FrontCopyMachine (machine)
open FrontCopyRepeatedSchedules (older_step older_trace)
open FirstCommPhysicalPrefixes (NoMeeting)
open FirstCommSeed (raw state)
open GroupedReferenceProjection (charge)
open RepeatedNextMeeting (afterDelay endpoint)
open SecondMeetingBinding (Site)

/-- Choose either output of the physical COMM by its source use. After any
    quiet delay, recover both producers and fire this pair on FrontCopy.
    The successor is fixed for all subsequent quiet physical prefixes. -/
theorem cross_newborn (alt use : Bool)
    (pre : Trace (Fire machine) cs (graphOf (raw alt)) atPair) (before : NoMeeting cs) :
    ∃ g fs f u, graphOf g = atPair ∧ cs = fs.map charge ∧
      RepeatedNewbornCrossing.outputUse alt f.positiveId = some use ∧
      (Site.grid use).Origin (afterDelay alt g fs).past f.positiveId f.negativeId ∧
      (∀ moves, RepeatedBinderHistory.Exposes moves → ∀ i j,
        (Site.grid use).probe moves (afterDelay alt g fs) f.positiveId f.negativeId i j =
          some (if i == j then [RepeatedBinderHistory.expected i use] else [])) ∧
      (∀ d, PreservesBinding (BindingChoice.binding ((Site.grid use).probe
        RepeatedBinderHistory.defaultMoves (afterDelay alt g fs) f.positiveId f.negativeId)) d ↔ d = true) ∧
      f.action = actionOf .dupPos .dupNeg true ∧ Fire machine atPair (charge f) (graphOf u) ∧
      ∀ {ds target}, Trace (Fire machine) ds (graphOf u) target → NoMeeting ds →
        ∃ hs r, ds = hs.map charge ∧
          Trace HistoryOracle.VerifiedFire ((state alt).past.reverse ++ (fs ++ f :: hs)) RepeatedTrace.initial r ∧
          (∀ k, FirstCommReadback.atFuel r k = GroupedKeyedObservation.atFuel target k) ∧
          ∀ v, RetainedRoot.physical target v ↔ (IntervalRoot.reference FirstCommReadback.keyAt).denotes r v := by
  have closed : RepeatedSource.source.Closed :=
    (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
  obtain ⟨g,fs,here,delay,paid⟩ := FirstCommPhysicalPrefixes.lift_frames closed
    (older_trace pre before) rfl (FirstCommSeed.physical alt)
  have off : SoleFanAncestry.separate fs = true := by
    simpa [SoleFanAncestry.separate] using FirstCommPhysicalPrefixes.separate_of_charges (paid ▸ before)
  obtain ⟨f,u,edge,pin,pos,neg,cells,unique,_,_,ann,tail⟩ :=
    RepeatedNewbornCrossing.cross_output alt use delay off
  exact ⟨g,fs,f,u,here,paid,pin,⟨pos,neg⟩,cells,unique,ann,
    here ▸ FrontCopyRepeatedSchedules.fire_of_framed edge (by simp [ann,actionOf]),
    fun run quiet => tail (older_trace run quiet) quiet⟩

/-- After either first COMM on the repeated-call input, a scheduler may delay
    and then fire any fan pair. The physical charge and every exposing source
    history select ANN at that occurrence. The site and its producing frames
    are fixed before any subsequent fan-free continuation is chosen. -/
theorem all_continuations (alt : Bool)
    (pre : Trace (Fire machine) cs (graphOf (raw alt)) atPair) (before : NoMeeting cs)
    (event : Fire machine atPair c afterPair) (fan : (c.commit.bind Action.pairing).isSome = true) :
    c.commit.bind Action.pairing = some true ∧
    ∃ g fs f, ∃ s : Site, graphOf g = atPair ∧ cs = fs.map charge ∧ c = charge f ∧
      (f.positiveId,f.negativeId) = (s.pos alt,s.neg alt) ∧
      s.Origin (afterDelay alt g fs).past f.positiveId f.negativeId ∧
      (∀ moves, s.Seen moves →
        (∀ i j, s.probe moves (afterDelay alt g fs) f.positiveId f.negativeId i j =
          some (if i == j then [s.expected i] else [])) ∧
        BindingChoice.select (s.probe moves (afterDelay alt g fs) f.positiveId f.negativeId) = some true ∧
        ∀ d, PreservesBinding (BindingChoice.binding
          (s.probe moves (afterDelay alt g fs) f.positiveId f.negativeId)) d ↔ d = true) ∧
      (∀ provide, HistoryOracle.queryWith provide (afterDelay alt g fs) f.positiveId f.negativeId = some true) ∧
      ∀ {ds target}, Trace (Fire machine) ds afterPair target → NoMeeting ds →
        ∃ h hs, graphOf h = target ∧ ds = hs.map charge ∧
          Trace (Fire machine) ((state alt).past.reverse.map charge ++ (cs ++ c :: ds))
            (graphOf (GroupedRequestMachine.init RepeatedTrace.placement RepeatedSource.source)) target ∧
          Trace HistoryOracle.VerifiedFire ((state alt).past.reverse ++ (fs ++ f :: hs))
            RepeatedTrace.initial (endpoint alt h fs f hs) ∧
          (∀ k, FirstCommReadback.atFuel (endpoint alt h fs f hs) k = GroupedKeyedObservation.atFuel target k) ∧
          ∀ v, RetainedRoot.physical target v ↔
            (IntervalRoot.reference FirstCommReadback.keyAt).denotes (endpoint alt h fs f hs) v := by
  obtain ⟨_,older,same⟩ := older_step event
  obtain ⟨g,fs,f,s,u,delay,paid,here,cross,cost,oldTarget,cert,_⟩ :=
    RepeatedNextMeeting.all_continuations alt (older_trace pre before) before older fan
  have ann : c.commit.bind Action.pairing = some true := by simp [cost,charge,cert.patch,actionOf]
  have there := oldTarget.trans (same (by simp [ann]))
  have quiet := FirstCommPhysicalPrefixes.separate_of_charges (paid ▸ before)
  have off : SoleFanAncestry.separate fs = true := by simpa [SoleFanAncestry.separate] using quiet
  have isFan : f.action.pairing.isSome = true := by rw [cert.patch]; rfl
  refine ⟨ann,g,fs,f,s,here,paid,cost,cert.position,cert.origin,?_,?_,?_⟩
  · intro moves seen
    have cells := cert.cells moves seen
    exact ⟨cells,(BindingChoice.select_eq_some_iff _ _).mpr
      (RepeatedEarlyMeetings.diagonal (w := fun i _ => s.expected i) cells),cert.choice moves seen⟩
  · intro provide
    let o := HistoryOracle.extend (fun _ _ _ => false)
    have prefixRun := HistoryOracle.replay_verified (HistoryOracle.RepeatedBinderRuns.ninth_comm alt).2.2
      (fun _ _ _ => false)
    have toPair : Trace (RefFire o) fs (state alt) (afterDelay alt g fs) := by
      simpa only [FirstCommSeed.erase_raw] using
        FirstCommPhysicalPrefixes.native delay off o (state alt).past
    obtain ⟨_,initialFrames,_⟩ := prefixRun.labels
    have path := (initialFrames.append toPair).steps
    exact (HistoryOracle.queryWith_iff provide path).mpr ((HistoryOracle.query_iff path).mp
      (RepeatedSecondSourceReplay.query_next alt delay off cross isFan))
  · intro ds target suffix noFans
    have closed : RepeatedSource.source.Closed :=
      (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
    obtain ⟨h,hs,last,tail,charges⟩ := FirstCommPhysicalPrefixes.lift_frames closed
      (older_trace suffix noFans) there (((FirstCommSeed.physical alt).append delay).append (.cons cross .nil))
    have clean := FirstCommPhysicalPrefixes.separate_of_charges (charges ▸ noFans)
    obtain ⟨fuel,root⟩ := RepeatedNextReadback.read_after alt delay quiet cross cert.patch tail clean
    exact ⟨h,hs,last,charges,(FrontCopyRepeatedSchedules.reachable alt).append (pre.append (.cons event suffix)),
      RepeatedSecondSourceReplay.verified_interval alt delay off cross isFan tail
        (by simpa [SoleFanAncestry.separate] using clean),last ▸ fuel,last ▸ root⟩

end S8S10.PortOrigin.RepeatedPostCommSource
