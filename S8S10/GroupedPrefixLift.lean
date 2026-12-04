import S8S10.GroupedReferenceReplay
import S8S10.RepresentativeTraces

namespace S8S10.PortOrigin.GroupedRepresentativeFrames

open GroupedRequestMachine (Node machine implementation init erase)
open GroupedReferenceProjection (Site Framed RawFire charge FanAgrees)
open GroupedReferenceReplay (FanSound)
open RepresentativeFire (PortsDeclared)
open Schedule (Trace)

private theorem raw_iff {g h : Net Node} :
    RepresentativeLift.RawFire machine g c h ↔ RawFire g c h := by
  constructor
  · intro edge
    cases edge with
    | @fire i j a b patch active choice =>
      exact .fire (s := ⟨i,j,a,b⟩) active (by simp [Site.fire,choice])
  · intro edge
    cases edge with
    | fire active fired =>
      obtain ⟨patch,choice,paid⟩ := Option.bind_eq_some_iff.mp fired
      cases paid
      exact .fire active choice

private theorem preserve_declared (trace : Trace Framed fs g h) (start : PortsDeclared g) :
    PortsDeclared h := by
  induction trace with
  | nil => exact start
  | cons edge _ ih =>
    exact ih ((raw_iff.mpr (GroupedReferenceProjection.frame_raw edge)).declared start)

/-- The particular raw state already chosen by the framed prefix is a
    valid representative for lifting the next quotient step. -/
theorem prefix_declared (closed : t.Closed) (pre : Trace Framed fs (init A t) raw) :
    PortsDeclared raw := preserve_declared pre (.of_wellFormed (implementation.initialWF A t closed))

theorem physical_frame_from (closed : t.Closed) (pre : Trace Framed fs (init A t) raw)
    (step : Fire machine (graphOf raw) c target) :
    ∃ u f, Framed raw f u ∧ c = charge f ∧ graphOf u = target := by
  obtain ⟨u,edge,atTarget⟩ := RepresentativeLift.lift_step (prefix_declared closed pre) step
  obtain ⟨f,framed,paid⟩ := GroupedReferenceProjection.raw_frame (raw_iff.mp edge)
  exact ⟨u,f,framed,paid,atTarget⟩

/-- Recover the pairing bit from the successful table lookup itself. Its
    soundness only needs to be consulted if this physical action is fan/fan. -/
theorem agreement_of_sound (step : Framed raw f u) (sound : FanSound o ⟨erase raw,past⟩ raw f) :
    FanAgrees o past f := by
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
        obtain ⟨bit,decided,aux⟩ := Option.bind_eq_some_iff.mp choice
        obtain ⟨rhs,_,built⟩ := Option.bind_eq_some_iff.mp aux
        cases built
        cases Option.some.inj commit
        intro pos neg
        change a = .dupPos at pos
        change b = .dupNeg at neg
        subst a
        subst b
        exact congrArg some (sound rfl rfl p n pair bit decided)

theorem reflect_of_sound (step : Framed raw f u) (sound : FanSound o ⟨erase raw,past⟩ raw f) :
    RefFire o ⟨erase raw,past⟩ f ⟨erase u,f :: past⟩ :=
  GroupedReferenceProjection.reflect_step step (agreement_of_sound step sound)

end S8S10.PortOrigin.GroupedRepresentativeFrames
