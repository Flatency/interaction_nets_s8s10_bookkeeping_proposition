import S8S10.NextMeetingDecision
import S8S10.RepeatedNextReadback

namespace S8S10.PortOrigin.RepeatedNextMeeting

open GroupedReferenceProjection (Framed charge)
open GroupedRequestMachine (Node machine erase)
open FirstCommSeed (raw state)
open SecondMeetingBinding (Site)
open WaitingFanCoverage (Waiting)
open SoleFanAncestry (separate)
open Schedule (Trace)

private theorem closed : RepeatedSource.source.Closed :=
  (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem principal_count (alt : Bool) :
    WaitingFanCoverage.principalCount (graphOf (SecondMeetingRuns.saturated alt)) = 3 := by
  cases alt <;> decide +kernel

/-- Exhaustive at every finite delay from either verified COMM prefix. -/
theorem sites (alt : Bool) (pre : Trace Framed fs (raw alt) g) (off : separate fs = true)
    (pair : Waiting g p n) : ∃ s : Site, (p,n) = (s.pos alt,s.neg alt) := by
  obtain ⟨_,finish,only⟩ := SecondMeetingRuns.exhausted alt
  have distinct :
      let addr := fun (s : Site) => WaitingFanCoverage.unordered (s.pos alt) (s.neg alt)
      addr (.grid false) ≠ addr (.grid true) ∧ addr (.grid false) ≠ addr .outerIdentity ∧
        addr (.grid true) ≠ addr .outerIdentity := by cases alt <;> decide
  rcases WaitingFanCoverage.three_waiting closed (FirstCommSeed.physical alt) finish only
      (SecondMeetingRuns.saturated_stop alt) (principal_count alt)
      (NextMeetingDecision.initial_waiting alt (.grid false))
      (NextMeetingDecision.initial_waiting alt (.grid true))
      (NextMeetingDecision.initial_waiting alt .outerIdentity) distinct pre off pair with a|b|c
  · exact ⟨.grid false,a⟩
  · exact ⟨.grid true,b⟩
  · exact ⟨.outerIdentity,c⟩

abbrev afterDelay (alt : Bool) (g : Net Node) (fs : List Frame) : RefState :=
  ⟨erase g,fs.reverse ++ (state alt).past⟩

def endpoint (alt : Bool) (h : Net Node) (fs : List Frame) (f : Frame) (hs : List Frame) : RefState :=
  ⟨erase h,hs.reverse ++ f :: (fs.reverse ++ (state alt).past)⟩

/-- On the interval containing this single meeting, consult its four source
    cells. The fallback totalizes queries outside the observation's domain. -/
def portOracle (s : Site) (moves : List Source.Addr) (fallback : Oracle) : Oracle :=
  fun r p n => (BindingChoice.select (s.probe moves r p n)).getD (fallback r p n)

/-- The producer, four source bindings, physical patch and both root
    observations all refer to the same scheduled occurrence. -/
structure Outcome (alt : Bool) (g h : Net Node) (fs : List Frame) (f : Frame)
    (hs : List Frame) (s : Site) : Prop where
  position : (f.positiveId,f.negativeId) = (s.pos alt,s.neg alt)
  origin : s.Origin (afterDelay alt g fs).past f.positiveId f.negativeId
  cells : ∀ moves, s.Seen moves → ∀ i j,
    s.probe moves (afterDelay alt g fs) f.positiveId f.negativeId i j =
      some (if i == j then [s.expected i] else [])
  choice : ∀ moves, s.Seen moves → ∀ d,
    PreservesBinding (BindingChoice.binding (s.probe moves (afterDelay alt g fs) f.positiveId f.negativeId)) d ↔
      d = true
  patch : f.action = actionOf .dupPos .dupNeg true
  reference : Trace (RefFire (fun _ _ _ => true)) (fs ++ f :: hs) (state alt) (endpoint alt h fs f hs)
  sourceReference : ∀ moves, s.Seen moves → ∀ fallback,
    Trace (RefFire (portOracle s moves fallback)) (fs ++ f :: hs) (state alt) (endpoint alt h fs f hs)
  fuel : ∀ k, FirstCommReadback.atFuel (endpoint alt h fs f hs) k = GroupedKeyedObservation.atFuel (graphOf h) k
  root : ∀ v, RetainedRoot.physical (graphOf h) v ↔
    (IntervalRoot.reference FirstCommReadback.keyAt).denotes (endpoint alt h fs f hs) v

/-- Only the presence of a fan/fan charge is specified at the distinguished
    step. Its decision and the matching reference continuation are derived. -/
theorem next_meeting (alt : Bool) (pre : Trace Framed fs (raw alt) g) (before : separate fs = true)
    (step : Framed g f u) (fan : f.action.pairing.isSome = true)
    (post : Trace Framed hs u h) (later : separate hs = true) : ∃ s, Outcome alt g h fs f hs s := by
  obtain ⟨s,pos⟩ := sites alt pre before (WaitingFanCoverage.waiting_of_step step fan)
  obtain ⟨pi,ni⟩ := Prod.mk.inj pos
  have ann := NextMeetingDecision.only_ann alt s pre before step pi ni
  let o : Oracle := fun _ _ _ => true
  have path : Trace (RefFire o) fs (state alt) (afterDelay alt g fs) := by
    simpa only [FirstCommSeed.erase_raw] using
      FirstCommPhysicalPrefixes.native pre before o (state alt).past
  have track := SecondMeetingBinding.tracked alt s path before
  have actual := GroupedReferenceProjection.reflect_step (past := (afterDelay alt g fs).past) step
    (o := o) (by intro _ _; simp [ann,o,actionOf])
  have tail := FirstCommPhysicalPrefixes.native post later o (f :: (afterDelay alt g fs).past)
  obtain ⟨fuel,root⟩ := RepeatedNextReadback.read_after alt pre
    (by simpa [separate] using before) step ann post (by simpa [separate] using later)
  refine ⟨s,pos,?_,?_,?_,ann,path.append (.cons actual tail),?_,fuel,root⟩
  · simpa only [pi,ni] using track.origin
  · intro moves seen i j
    simpa only [pi,ni] using SecondMeetingBinding.four_cells track seen i j
  · intro moves seen d
    simpa only [pi,ni] using NextMeetingDecision.source_iff alt s pre before seen d
  · intro moves seen fallback
    let src := portOracle s moves fallback
    have hit := SecondMeetingBinding.select_ann alt s path before seen
    have answer : src (afterDelay alt g fs) f.positiveId f.negativeId = true := by
      simp only [src,portOracle,pi,ni,hit,Option.getD_some]
    have pre' : Trace (RefFire src) fs (state alt) (afterDelay alt g fs) := by
      simpa only [FirstCommSeed.erase_raw] using FirstCommPhysicalPrefixes.native pre before src (state alt).past
    have prior : f.before = erase g := by cases step; rfl
    have edge := GroupedReferenceProjection.reflect_step (past := (afterDelay alt g fs).past) step
      (o := src) (by intro _ _; rw [prior]; exact ann ▸ congrArg some answer.symm)
    exact pre'.append (.cons edge (FirstCommPhysicalPrefixes.native post later src (f :: (afterDelay alt g fs).past)))

/-- The scheduler supplies only graph-quotient steps and their real costs.
    The lifting constructs the physical frames at which sources are probed. -/
theorem from_quotient (alt : Bool) (pre : Trace (Fire machine) cs (graphOf (raw alt)) atPair)
    (before : FirstCommPhysicalPrefixes.NoMeeting cs) (step : Fire machine atPair c afterPair)
    (fan : (c.commit.bind Action.pairing).isSome = true)
    (post : Trace (Fire machine) ds afterPair target) (later : FirstCommPhysicalPrefixes.NoMeeting ds) :
    ∃ g u h fs f hs s, Trace Framed fs (raw alt) g ∧ graphOf g = atPair ∧ cs = fs.map charge ∧
      Framed g f u ∧ graphOf u = afterPair ∧ c = charge f ∧
      Trace Framed hs u h ∧ graphOf h = target ∧ ds = hs.map charge ∧ Outcome alt g h fs f hs s := by
  have seed := FirstCommSeed.physical alt
  obtain ⟨g,fs,here,delay,paid⟩ := FirstCommPhysicalPrefixes.lift_frames closed pre rfl seed
  obtain ⟨u,f,meeting,cost,after_⟩ := GroupedRepresentativeFrames.physical_frame_from closed
    (seed.append delay) (here.symm ▸ step)
  obtain ⟨h,hs,last,tail,charges⟩ := FirstCommPhysicalPrefixes.lift_frames closed post after_
    ((seed.append delay).append (.cons meeting .nil))
  have offBefore := FirstCommPhysicalPrefixes.separate_of_charges (paid ▸ before)
  have offAfter := FirstCommPhysicalPrefixes.separate_of_charges (charges ▸ later)
  obtain ⟨s,result⟩ := next_meeting alt delay (by simpa [separate] using offBefore) meeting
    (by simpa only [cost,charge,Option.bind_some] using fan) tail (by simpa [separate] using offAfter)
  exact ⟨g,u,h,fs,f,hs,s,delay,here,paid,meeting,after_,cost,tail,last,charges,result⟩

/-- Choose the source site at the crossing, before a continuation is supplied.
    The same site, source development and oracle replay every finite branch
    out of the actual quotient successor up to its next fan meeting. -/
theorem all_continuations (alt : Bool) (pre : Trace (Fire machine) cs (graphOf (raw alt)) atPair)
    (before : FirstCommPhysicalPrefixes.NoMeeting cs) (step : Fire machine atPair c afterPair)
    (fan : (c.commit.bind Action.pairing).isSome = true) :
    ∃ g fs f s u, Trace Framed fs (raw alt) g ∧ cs = fs.map charge ∧ graphOf g = atPair ∧
      Framed g f u ∧ c = charge f ∧ graphOf u = afterPair ∧ Outcome alt g u fs f [] s ∧
      ∀ moves, s.Seen moves → ∀ fallback {ds target}, Trace (Fire machine) ds afterPair target →
        FirstCommPhysicalPrefixes.NoMeeting ds →
        ∃ h hs, graphOf h = target ∧ ds = hs.map charge ∧
          Trace (RefFire (portOracle s moves fallback)) (fs ++ f :: hs) (state alt) (endpoint alt h fs f hs) ∧
          (∀ k, FirstCommReadback.atFuel (endpoint alt h fs f hs) k = GroupedKeyedObservation.atFuel target k) ∧
          ∀ v, RetainedRoot.physical target v ↔
            (IntervalRoot.reference FirstCommReadback.keyAt).denotes (endpoint alt h fs f hs) v := by
  obtain ⟨g,fs,here,delay,paid⟩ := FirstCommPhysicalPrefixes.lift_frames closed pre rfl (FirstCommSeed.physical alt)
  obtain ⟨u,f,cross,cost,there⟩ := GroupedRepresentativeFrames.physical_frame_from closed
    ((FirstCommSeed.physical alt).append delay) (here.symm ▸ step)
  have off := FirstCommPhysicalPrefixes.separate_of_charges (paid ▸ before)
  have clean : separate fs = true := by simpa [separate] using off
  obtain ⟨s,cert⟩ := next_meeting alt delay clean cross
    (by simpa only [cost,charge,Option.bind_some] using fan) .nil rfl
  refine ⟨g,fs,f,s,u,delay,paid,here,cross,cost,there,cert,?_⟩
  intro moves seen fallback ds target schedule noMeeting
  obtain ⟨h,hs,last,tail,charges⟩ := FirstCommPhysicalPrefixes.lift_frames closed schedule there
    (((FirstCommSeed.physical alt).append delay).append (.cons cross .nil))
  have offTail := FirstCommPhysicalPrefixes.separate_of_charges (charges ▸ noMeeting)
  obtain ⟨fuel,root⟩ := RepeatedNextReadback.read_after alt delay off cross cert.patch tail offTail
  have suffix := FirstCommPhysicalPrefixes.native tail (by simpa [separate] using offTail)
    (portOracle s moves fallback) (f :: (afterDelay alt g fs).past)
  have replay := (cert.sourceReference moves seen fallback).append suffix
  exact ⟨h,hs,last,charges,by simpa [endpoint,afterDelay,List.append_assoc] using replay,
    last ▸ fuel,last ▸ root⟩

end S8S10.PortOrigin.RepeatedNextMeeting
