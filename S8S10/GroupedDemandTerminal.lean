import S8S10.DemandTerminal
import S8S10.GroupedPrefixLift
import S8S10.GroupedReferenceObservation

namespace S8S10.PortOrigin.GroupedRequestMachine

open GroupedReferenceProjection (Framed FanAgrees Along)

/-- Read back this execution's committed bit at its chronological index.
    This oracle only witnesses a structural run for phase preservation. -/
private def recorded (fs : List Frame) : Oracle := fun r _ _ =>
  (fs[r.past.length]?.bind (fun f => f.action.pairing)).getD false

private theorem fan_bit (step : Framed g f h)
    (pos : f.action.positive = .dupPos) (neg : f.action.negative = .dupNeg) :
    ∃ b, f.action.pairing = some b := by
  cases step with
  | @fire c u action s pair fired commit =>
    obtain ⟨i,j,ca,cb⟩ := s
    cases ca with
    | manager _ m => exact nomatch m
    | core a p =>
      cases cb with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain ⟨patch,choice,paid⟩ := Option.bind_eq_some_iff.mp fired
        cases paid
        obtain ⟨bit,_,aux⟩ := Option.bind_eq_some_iff.mp choice
        obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp aux
        cases built
        cases Option.some.inj commit
        change a = .dupPos at pos
        change b = .dupNeg at neg
        subst a; subst b
        exact ⟨bit,rfl⟩

private theorem recorded_along (path : Schedule.Trace Framed fs g h) (past : List Frame) :
    Along (recorded (past.reverse ++ fs)) past fs := by
  induction path generalizing past with
  | nil => trivial
  | @cons g f g' fs h step _ ih =>
    constructor
    · intro pos neg
      obtain ⟨b,bit⟩ := fan_bit step pos neg
      simp [recorded,bit]
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (f :: past)

private theorem lift_frames (closed : t.Closed)
    (path : Schedule.Steps (PhysStep machine) k s target)
    (startEq : graphOf g = s) (pre : Schedule.Trace Framed past (init A t) g) :
    ∃ h fs, graphOf h = target ∧ Schedule.Trace Framed fs (init A t) h := by
  induction path generalizing past g with
  | nil => exact ⟨g,past,startEq,pre⟩
  | cons edge _ ih =>
    obtain ⟨c,step⟩ := edge
    obtain ⟨u,f,next,_,eq⟩ := GroupedRepresentativeFrames.physical_frame_from closed pre (startEq.symm ▸ step)
    exact ih eq (pre.append (.cons next .nil))

/-- For any reachable grouped graph, a successful physical terminal read is
    normal even before proving its fan answers preserve source binding. -/
theorem terminal_read_normal (s : Live implementation) (halt : Schedule.Terminal (RunStep implementation) s)
    (observed : readsDecorated s.val v) : v.normal = true := by
  obtain ⟨A,t,k,closed,path⟩ := s.property
  obtain ⟨h,fs,rep,frames⟩ := lift_frames closed path rfl (Schedule.Trace.nil (s := init A t))
  have agrees : Along (recorded fs) [] fs := by simpa using recorded_along frames []
  have native := GroupedReferenceProjection.reflect_frames frames agrees
  have initial : erase (init A t) = compileRoot A t := erase_decorate ..
  have run : Schedule.Trace (RefFire (recorded fs)) fs (refInit A t) ⟨erase h,fs.reverse⟩ := by
    simpa only [refInit,initial,List.append_nil] using native
  exact DemandPhase.terminal_normal closed run.steps ((terminal_erasure _ _ s rep).mp halt)
    ((observes_erasure s rep).mp observed)

end S8S10.PortOrigin.GroupedRequestMachine
