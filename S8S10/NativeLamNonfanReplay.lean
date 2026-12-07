import S8S10.FixedReference
import S8S10.NativeLamRequestRevisitWitness
import S8S10.NativeLamFrontCopyWitness

/-! Oracle-independent replay of the actual fixed delta-K prefix.
The generic report obligation below is the logical shape of public Fires;
it does not import or redefine SourceTableSemantics.Fires. -/
namespace S8S10.PortOrigin.NativeLamNonfanReplay

open NativeLamChainWitness (source s0 s1 s2 f0 f1 fire0 fire1)
open NativeLamRequestRevisitWitness (s3 f2 fire2)
open NativeLamFrontCopyWitness (f3 s4 fire3 no_pairing)

/-- Changing the oracle preserves both the entire state and the frame when
this actual event has no ANN/COMM decision. -/
theorem fire_any (edge : RefFire original r f u)
    (off : f.action.pairing = none) (other : Oracle) : RefFire other r f u :=
  FixedReference.switch_nonfan edge off other

/-- An actual non-fan event meets any proposed report obligation, because
there is no pairing answer to justify. The first conjunct also supplies a
constant-oracle firing, exactly as required by the public Fires definition. -/
theorem report_free (edge : RefFire original r f u)
    (off : f.action.pairing = none) (obligation : Bool → Prop) :
    (∃ bit : Bool, RefFire (fun _ _ _ => bit) r f u) ∧
      ∀ bit, f.action.pairing = some bit → obligation bit := by
  refine ⟨⟨false,fire_any edge off (fun _ _ _ => false)⟩,?_⟩
  intro bit paired
  rw [off] at paired
  cases paired

/-- The exact three frames and the full final state are unchanged for any
history-dependent oracle. The compile placement and event order are fixed. -/
theorem prefix_frames_any (other : Oracle) :
    Schedule.Trace (RefFire other) [f0,f1,f2]
      (refInit (fun _ => true) source) s3 :=
  .cons (fire_any fire0 rfl other)
    (.cons (fire_any fire1 rfl other) (.cons (fire_any fire2 rfl other) .nil))

theorem prefix_steps_any (other : Oracle) :
    Schedule.Steps (RefStep other) 3 (refInit (fun _ => true) source) s3 :=
  (prefix_frames_any other).steps

/-- The actual fourth event is a LAM-copy, so it remains the identical
state-and-history transition for every oracle as well. -/
theorem fourth_fire_any (other : Oracle) : RefFire other s3 f3 s4 :=
  fire_any fire3 no_pairing other

theorem four_frames_any (other : Oracle) :
    Schedule.Trace (RefFire other) [f0,f1,f2,f3]
      (refInit (fun _ => true) source) s4 :=
  .cons (fire_any fire0 rfl other)
    (.cons (fire_any fire1 rfl other)
      (.cons (fire_any fire2 rfl other) (.cons (fourth_fire_any other) .nil)))

theorem four_steps_any (other : Oracle) :
    Schedule.Steps (RefStep other) 4 (refInit (fun _ => true) source) s4 :=
  (four_frames_any other).steps

end S8S10.PortOrigin.NativeLamNonfanReplay
