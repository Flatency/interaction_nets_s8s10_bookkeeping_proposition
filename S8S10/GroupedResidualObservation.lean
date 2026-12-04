import S8S10.GroupedResidualTrace

namespace S8S10.PortOrigin.GroupedResidualObservation

open GroupedSelfLive (src place nf)
open GroupedSelfBlocked (stop p n)
open GroupedSelfConsequences (seed)
open SourceTableSemantics (Reader Fires Justifies)
open ReachableSourceReference (closedInputs TerminalResult)
open SourceDecisionView (Covered Site)
open Schedule (Trace Unlabelled MaximalRun)

set_option maxRecDepth 100000
set_option maxHeartbeats 300000

private theorem read_bit {obs : ReferenceObservation} {r : RefState} (right : ∀ v, obs.denotes r v ↔ d = true ∧ v = nf)
    (hit : ∃ v, obs.denotes r v ∧ LampingProjection.LampingResult src v) : d = true :=
  hit.elim (fun v h => ((right v).mp h.1).1)

theorem result_of_admission {R : Reader} (sound : TerminalResult R ResidualRequestReadback.observation)
    (initial : Justifies R src GroupedSelfLive.meeting 20 25 false)
    (allowed : Justifies R src stop (p site) (n site) x)
    (next : Justifies R src (first site x) (p (!site)) (n (!site)) y) :
    leftChoice site x y = true := by
  have tr : Trace (Fires R src) (frames site x y) seed (last site x y) :=
    (GroupedSelfBlocked.path_if R initial).append (suffix_if (site := site) (x := x) (y := y) allowed next)
  have clear : ReferenceCertificate.stopped (last site x y).net = true :=
    (ReferenceCertificate.stopped_iff (fun _ _ _ => true) (last site x y)).mpr
      ((ref_terminal_iff (fun _ _ _ => true) (last site x y)).mpr (terminal site x y))
  exact read_bit (obs := ResidualRequestReadback.observation) (r := last site x y) (d := leftChoice site x y)
    (retained site x y) (@sound place src (frames site x y) (last site x y) GroupedSelfLive.closed tr clear)

theorem other_covered {R : Reader} (cover : Covered R closedInputs)
    (initial : Justifies R src GroupedSelfLive.meeting 20 25 false)
    (picked : Justifies R src stop (p site) (n site) x) :
    ∃ y, Justifies R src (first site x) (p (!site)) (n (!site)) y := by
  have edge := fire (GroupedSelfBlocked.live site) picked
  let w : Site R closedInputs := ⟨place,src,GroupedSelfLive.closed,
    GroupedSelfBlocked.frames ++ [frame stop site x],first site x,p (!site),n (!site),
    (GroupedSelfBlocked.path_if R initial).append (.cons edge .nil),other_live site x⟩
  exact cover w

/-- Terminal soundness and coverage force ANN at (28,39) in the actual
    31-step state. No order independence or stability under delays is assumed. -/
theorem left_at_stop {R : Reader} (cover : Covered R closedInputs)
    (sound : TerminalResult R ResidualRequestReadback.observation) :
    ∀ d, Justifies R src stop 28 39 d ↔ d = true := by
  obtain ⟨firstLaw,sites⟩ := GroupedReferenceObligation.retained cover sound
  have ini := (firstLaw false).mpr rfl
  have must {d} (h : Justifies R src stop 28 39 d) : d = true := by
    obtain ⟨y,next⟩ := other_covered (site := false) cover ini h
    exact result_of_admission (site := false) sound ini h next
  obtain ⟨b,ok⟩ := sites false
  have only := must ok
  subst b
  intro d
  exact ⟨must,fun eq => eq ▸ ok⟩

/-- The same constraint survives if (29,45) is fired first, with either
    admitted bit. The first patch leaves the other two principals live. -/
theorem left_after_right {R : Reader} (cover : Covered R closedInputs)
    (sound : TerminalResult R ResidualRequestReadback.observation)
    (pick : Justifies R src stop 29 45 d) :
    ∀ b, Justifies R src (first true d) 28 39 b ↔ b = true := by
  have ini := ((GroupedReferenceObligation.retained cover sound).1 false).mpr rfl
  have must {b} (next : Justifies R src (first true d) 28 39 b) : b = true :=
    result_of_admission (site := true) sound ini pick next
  obtain ⟨b,ok⟩ := other_covered (site := true) cover ini pick
  have only := must ok
  subst b
  intro x
  refine ⟨must,?_⟩
  rintro rfl
  exact ok

/-- For either bit at (29,45), taking ANN at (28,39) yields a terminal
    continuation with the correct retained result. This statement does
    not grant either choice to a particular source reader. -/
theorem right_options (b : Bool) :
    NoActivePair nativeSignature (last true b true).net ∧
    (∀ v, ResidualRequestReadback.observation.denotes (last true b true) v ↔ v = nf) ∧
    (frames true b true).length = (if b then 37 else 43) :=
  ⟨terminal true b true,fun v => (retained true b true v).trans (and_iff_right rfl),by cases b <;> apply length⟩

private theorem empty_tail (tr : Trace E xs r z) (halt : Schedule.Terminal (Unlabelled E) r) : xs = [] := by
  cases tr with
  | nil => rfl
  | cons h _ => exact (halt _ ⟨_,h⟩).elim

private theorem reader_halt (R : Reader) (site x y : Bool) :
    Schedule.Terminal (Unlabelled (Fires R src)) (last site x y) := by
  rintro z ⟨f,⟨d,edge⟩,_⟩
  exact (ref_terminal_iff (fun _ _ _ => d) _).mpr (terminal site x y) z ⟨f,edge⟩

/-- Finite agreement adds a restriction that correct terminal terms alone
    did not distinguish on these runs. Since the two correct replays have
    different numbers of commits, at most one bit may be offered at (29,45). -/
theorem right_unique {R : Reader} (cover : Covered R closedInputs)
    (sound : TerminalResult R ResidualRequestReadback.observation) (law : SourceFiniteAgreement.Law R) :
    ∃ d, ∀ b, Justifies R src stop 29 45 b ↔ b = d := by
  obtain ⟨firstLaw,sites⟩ := GroupedReferenceObligation.retained cover sound
  have ini := (firstLaw false).mpr rfl
  have full {b} (ok : Justifies R src stop 29 45 b) :
      Trace (Fires R src) (frames true b true) seed (last true b true) :=
    (GroupedSelfBlocked.path_if R ini).append (suffix_if (site := true) ok ((left_after_right cover sound ok true).mpr rfl))
  have apart (l : Justifies R src stop 29 45 false) (h : Justifies R src stop 29 45 true) : False := by
    obtain ⟨xs,ys,r,z,a,b,perm,_,_⟩ := law GroupedSelfLive.closed place .nil (full l) (full h)
    have e := perm.length_eq
    simp only [empty_tail a (reader_halt R true false true),empty_tail b (reader_halt R true true true),
      List.append_nil,List.length_map,(right_options false).2.2,(right_options true).2.2] at e
    contradiction
  obtain ⟨d,ok⟩ := sites true
  refine ⟨d,fun b => ⟨fun alt => ?_,fun eq => eq ▸ ok⟩⟩
  cases b <;> cases d <;> first | rfl | exact (apart alt ok).elim | exact (apart ok alt).elim

end S8S10.PortOrigin.GroupedResidualObservation
