import S8S10.RepeatedNextMeeting
import S8S10.FrontCopyMachine

namespace S8S10.PortOrigin.FrontCopyRepeatedSchedules

open GroupedRequestMachine (Node Record decorate erase init)
open GroupedRequestOrigins (localNewborn)
open FrontCopyMachine (machine newborn)
open GroupedReferenceProjection (Framed charge)
open FirstCommPhysicalPrefixes (NoMeeting)
open FirstCommSeed (raw state)
open Schedule (Trace)

private theorem patch_eq (chosen : nativeRhs d a b = some rhs)
    (safe : (actionOf a b d).pairing ≠ some false) (p n : Record) :
    decorate rhs (fun i _ => newborn a b p n rhs i) = decorate rhs (fun i _ => localNewborn a b p n rhs i) := by
  by_cases both : a = .dupPos ∧ b = .dupNeg
  · obtain ⟨rfl,rfl⟩ := both
    cases d with
    | false => exact (safe rfl).elim
    | true =>
      have eq : some (Net.mk [] [(.pin 0,.pin 2),(.pin 1,.pin 3)]) = some rhs := chosen
      cases Option.some.inj eq
      rfl
  · apply congrArg (decorate rhs)
    funext i _
    unfold newborn
    split
    · exact (both ⟨rfl,rfl⟩).elim
    · rfl

/-- The change to copied fronts leaves charges unchanged. Away from COMM
    it also leaves the complete decorated successor unchanged. -/
private theorem older_patch (chosen : machine.rule pa nb = some patch) :
    ∃ old, GroupedRequestMachine.machine.rule pa nb = some old ∧ old.commit = patch.commit ∧
      (patch.commit.bind Action.pairing ≠ some false → old = patch) := by
  cases pa with
  | manager _ m => exact nomatch m
  | core a p =>
    cases nb with
    | manager _ m => exact nomatch m
    | core b n =>
      obtain ⟨d,decision,rest⟩ := Option.bind_eq_some_iff.mp chosen
      obtain ⟨rhs,hit,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      refine ⟨⟨decorate rhs (fun i _ => localNewborn a b p n rhs i),some (actionOf a b d)⟩,
        by simp [GroupedRequestMachine.machine,GroupedRequestMachine.rule,decision,hit],rfl,?_⟩
      intro safe
      simp only [Patch.mk.injEq,and_true]
      exact (patch_eq hit safe p n).symm

private theorem newer_patch (chosen : GroupedRequestMachine.machine.rule pa nb = some patch)
    (safe : patch.commit.bind Action.pairing ≠ some false) : machine.rule pa nb = some patch := by
  cases pa with
  | manager _ m => exact nomatch m
  | core a p =>
    cases nb with
    | manager _ m => exact nomatch m
    | core b n =>
      obtain ⟨d,decision,rest⟩ := Option.bind_eq_some_iff.mp chosen
      obtain ⟨rhs,hit,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      simp [machine,FrontCopyMachine.rule,decision,hit,patch_eq hit safe p n]

theorem older_step (fire : Fire machine g c h) :
    ∃ u, Fire GroupedRequestMachine.machine g c u ∧ (c.commit.bind Action.pairing ≠ some false → u = h) := by
  cases fire with
  | @fire raw i j pa nb patch live chosen =>
    obtain ⟨old,found,paid,same⟩ := older_patch chosen
    exact ⟨_,by simpa only [paid,noManagers] using Fire.fire (B := GroupedRequestMachine.machine) live found,
      fun safe => congrArg (fun p => graphOf (contract (cellSignature Record Empty) raw i j pa nb p.rhs)) (same safe)⟩

theorem older_trace (path : Trace (Fire machine) cs g h) (off : NoMeeting cs) :
    Trace (Fire GroupedRequestMachine.machine) cs g h := by
  induction path with
  | nil => exact .nil
  | cons step _ ih =>
    obtain ⟨_,prior,same⟩ := older_step step
    exact .cons (same (by simp [off _ List.mem_cons_self]) ▸ prior)
      (ih fun c hc => off c (List.mem_cons_of_mem _ hc))

/-- The frame names the actual revised-machine redex and the entire raw
    successor with its records. -/
def NewFrame (g : Net Node) (f : Frame) (u : Net Node) : Prop :=
  f.before = erase g ∧ ∃ a b patch,
    ActiveAt (cellSignature Record Empty) g f.positiveId f.negativeId a b ∧
    machine.rule a b = some patch ∧ patch.commit = some f.action ∧
    u = contract (cellSignature Record Empty) g f.positiveId f.negativeId a b patch.rhs

private theorem new_frame (old : Framed g f u) (safe : f.action.pairing ≠ some false) : NewFrame g f u := by
  cases old with
  | fire live selected paid =>
    obtain ⟨patch,rule,out⟩ := Option.bind_eq_some_iff.mp selected
    cases out
    change patch.commit = some _ at paid
    exact ⟨rfl,_,_,patch,live,newer_patch rule (by rw [paid]; exact safe),paid,rfl⟩

theorem fire_of_framed (old : Framed g f u) (safe : f.action.pairing ≠ some false) :
    Fire machine (graphOf g) (charge f) (graphOf u) := by
  obtain ⟨_,a,b,patch,live,rule,paid,rfl⟩ := new_frame old safe
  simpa only [paid,noManagers,charge] using Fire.fire (B := machine) live rule

private theorem new_trace (old : Trace Framed fs g u) (off : NoMeeting (fs.map charge)) :
    Trace NewFrame fs g u := by
  induction old with
  | nil => exact .nil
  | @cons g f u fs last edge _ ih =>
    have none : f.action.pairing = Option.none := off _ List.mem_cons_self
    exact .cons (new_frame edge (by simp [none]))
      (ih fun c hc => off c (List.mem_cons_of_mem _ hc))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reachable (alt : Bool) :
    Trace (Fire machine) ((state alt).past.reverse.map charge)
      (graphOf (init RepeatedTrace.placement RepeatedSource.source)) (graphOf (raw alt)) := by
  let script := (state alt).past.reverse.map (fun f => (f.positiveId,f.negativeId))
  have hit : FrontCopyMachine.replay (init RepeatedTrace.placement RepeatedSource.source) script =
      some ((state alt).past.reverse.map charge,raw alt) := by cases alt <;> decide +kernel
  exact (FrontCopyMachine.replay_trace hit).1

/-- The scheduler can still choose any of the three sites after each
    finite fan-free delay. Its physical rule and four source cells are
    evaluated on that very occurrence. -/
theorem enabled_at_each_site (alt : Bool) (s : SecondMeetingBinding.Site)
    (pre : Trace (Fire machine) cs (graphOf (raw alt)) atPair) (before : NoMeeting cs) :
    ∃ g fs u, Trace NewFrame fs (raw alt) g ∧ graphOf g = atPair ∧ cs = fs.map charge ∧
      NewFrame g ⟨erase g,s.pos alt,s.neg alt,actionOf .dupPos .dupNeg true⟩ u ∧
      ∀ moves, s.Seen moves → ∀ i j,
        s.probe moves (RepeatedNextMeeting.afterDelay alt g fs) (s.pos alt) (s.neg alt) i j =
          some (if i == j then [s.expected i] else []) := by
  have closed : RepeatedSource.source.Closed :=
    (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
  obtain ⟨g,fs,here,delay,paid⟩ := FirstCommPhysicalPrefixes.lift_frames closed
    (older_trace pre before) rfl (FirstCommSeed.physical alt)
  have off : SoleFanAncestry.separate fs = true := by
    simpa [SoleFanAncestry.separate] using FirstCommPhysicalPrefixes.separate_of_charges (paid ▸ before)
  obtain ⟨u,meeting⟩ := NextMeetingDecision.exists_ann alt s delay off
  refine ⟨g,fs,u,new_trace delay (paid ▸ before),here,paid,new_frame meeting (by simp [actionOf]),?_⟩
  have path := FirstCommPhysicalPrefixes.native delay off (fun _ _ _ => true) (state alt).past
  rw [FirstCommSeed.erase_raw] at path
  exact fun _ seen => SecondMeetingBinding.four_cells (SecondMeetingBinding.tracked alt s path off) seen

theorem from_quotient (alt : Bool) (pre : Trace (Fire machine) cs (graphOf (raw alt)) atPair)
    (before : NoMeeting cs) (step : Fire machine atPair c afterPair)
    (fan : (c.commit.bind Action.pairing).isSome = true)
    (post : Trace (Fire machine) ds afterPair target) (later : NoMeeting ds) :
    ∃ g u h fs f hs s, Trace NewFrame fs (raw alt) g ∧ graphOf g = atPair ∧ cs = fs.map charge ∧
      NewFrame g f u ∧ graphOf u = afterPair ∧ c = charge f ∧
      Trace NewFrame hs u h ∧ graphOf h = target ∧ ds = hs.map charge ∧
      RepeatedNextMeeting.Outcome alt g h fs f hs s := by
  have delay := older_trace pre before
  obtain ⟨_,candidate,same⟩ := older_step step
  obtain ⟨_,_,_,_,f,_,_,_,_,_,_,_,cost,_,_,_,proof⟩ :=
    RepeatedNextMeeting.from_quotient alt delay before candidate fan .nil (by intro _ mem; cases mem)
  have ann : c.commit.bind Action.pairing = some true := by simp [cost,charge,proof.patch,actionOf]
  have exactTarget := same (by simp [ann])
  obtain ⟨g,u,h,fs,f,hs,s,delay,here,paid,meeting,after_,cost,tail,stop,charges,result⟩ :=
    RepeatedNextMeeting.from_quotient alt delay before (exactTarget ▸ candidate) fan (older_trace post later) later
  exact ⟨g,u,h,fs,f,hs,s,new_trace delay (paid ▸ before),here,paid,
    new_frame meeting (by simp [result.patch,actionOf]),after_,cost,new_trace tail (charges ▸ later),
    stop,charges,result⟩

end S8S10.PortOrigin.FrontCopyRepeatedSchedules
