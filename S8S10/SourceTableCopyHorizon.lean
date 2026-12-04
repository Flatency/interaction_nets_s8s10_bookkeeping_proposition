import S8S10.SourceTableCofinal
import S8S10.SourceTableDriverCriterion

namespace S8S10.PortOrigin.SourceTableCopyHorizon

open Schedule (Trace Terminal)
open CofinalProducerSchedules (Prefix Includes Horizon)
open SourceTableSemantics (Fires Compatible)
open SourceTableReference (Covered)
open SourceTableDriverCriterion (BoundsCopies)
open FrontCopyFanHistory (compareRequests)
open AffinePotential (copies copiesSyntaxOrComm)
open ProducerScheduleCoverage (Event events)

private def isCopy (e : Event) := e.charge.commit.any copiesSyntaxOrComm

private theorem count_events (past fs : List Frame) :
    (events past fs).countP isCopy = copies (fs.map Frame.action) := by
  induction fs generalizing past with
  | nil => rfl
  | cons f fs ih =>
    simp only [events,List.countP_cons,List.map_cons,copies,List.countP_cons] at *
    rw [ih]
    rfl

/-- Event inclusion retains multiplicities and includes garbage. -/
theorem copy_le (inc : Includes xs ys) : copies (xs.map Frame.action) ≤ copies (ys.map Frame.action) := by
  obtain ⟨extra,perm⟩ := inc
  have eq : (events [] ys).countP isCopy = (events [] xs ++ extra).countP isCopy :=
    perm.countP_congr (fun _ _ => rfl)
  rw [List.countP_append,count_events,count_events] at eq
  omega

abbrev stage := ExecutableProducerSchedule.chain

/-- A common bound on one nested execution is the same bound on all
    schedules, not a sum over schedules. -/
theorem bounds_iff (ok : Compatible R) (ct : t.Closed) (cover : Covered R A t) (b : Nat) :
    BoundsCopies R A t b ↔ ∀ h, copies ((stage A t h).frames.map Frame.action) ≤ b := by
  constructor
  · intro bound h
    exact bound ((SourceTableNativeCoverage.native_iff ok ct cover).mpr (stage A t h).path)
  · intro bound fs r path
    have native := ((SourceTableSemantics.explained_iff ok ct (.nil (s := refInit A t))).mp path).1
    exact Nat.le_trans (copy_le (ExecutableProducerSchedule.horizon ct A fs.length native (Nat.le_refl _))) (bound _)

/-- When a cofinal checkpoint has fewer than h interactions, even one
    further native step would have been included at this same checkpoint. -/
theorem stopped_of_short (s : Prefix A t) (covers : Horizon s h) (short : s.frames.length < h) :
    Terminal (RefStep compareRequests) s.last := by
  rintro v ⟨f,edge⟩
  have more := s.path.append (.cons edge .nil)
  have inc := covers more (by simpa using short)
  have bad := inc.length_le
  simp at bad
  omega

/-- A single numeric stopping test for a covered all-LAPP input. Source
    normalization is not used in either direction. -/
theorem short_iff_copy_bound (ok : Compatible R) (ct : t.Closed) (cover : Covered R A t) :
    (∃ h, (stage A t h).frames.length < h) ↔ ∃ b, BoundsCopies R A t b := by
  constructor
  · rintro ⟨h,short⟩
    let s := stage A t h
    have stop := stopped_of_short s (ExecutableProducerSchedule.horizon ct A h) short
    let sim := FrontCopyFanRefinement.refinement
    obtain ⟨_,done_,_⟩ := sim.drive_of_halt FrontCopyMachine.commit_visible (sim.initial A t ct) s.path.steps stop
    exact (SourceTableDriverCriterion.bounded_iff_native ok ct cover).mpr
      ((FrontCopyFanRefinement.halt_iff_bounded_copies ct A).mp ⟨_,_,done_⟩)
  · rintro ⟨b,bound⟩
    let h := 6 * (compileRoot A t).nodes.length + 11*b + 1
    let s := stage A t h
    have len := AffinePotential.compiled_prefix ct s.path
    have copy := (bounds_iff ok ct cover b).mp bound h
    change copies (s.frames.map Frame.action) ≤ b at copy
    exact ⟨h,by dsimp only [h]; change s.frames.length < _; omega⟩

end S8S10.PortOrigin.SourceTableCopyHorizon
