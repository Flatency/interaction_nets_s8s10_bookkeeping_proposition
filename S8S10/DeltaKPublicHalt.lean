import S8S10.DeltaKCrossBirthPublic
import S8S10.NativeCheckpointCoverage
import S8S10.CompleteKeySpecification

namespace S8S10.PortOrigin.DeltaKPublicHalt
open DeltaKPhysical
open OriginalD0CheckedProgress (reader)
open Schedule (Trace)
open SourceTableSemantics (Fires)

def frames := [f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11]

private theorem nonfan (edge : RefFire o r f s) (off : f.action.pairing = none) :
    Fires reader source r f s :=
  SourceTableSemantics.of_justified edge (by intro b paired; rw [off] at paired; cases paired)

theorem trace : Trace (Fires reader source) frames s0 s12 :=
  .cons (nonfan fire0 rfl) (.cons (nonfan fire1 rfl) (.cons (nonfan fire2 rfl)
    (.cons (nonfan fire3 rfl) (.cons DeltaKCrossBirthPublic.public_ann
      (.cons (nonfan fire5 rfl) (.cons (nonfan fire6 rfl) (.cons (nonfan fire7 rfl)
        (.cons (nonfan fire8 rfl) (.cons (nonfan fire9 rfl) (.cons (nonfan fire10 rfl)
          (.cons (nonfan fire11 rfl) .nil)))))))))))

theorem halt : frames.length = 12 ∧ NoActivePair nativeSignature s12.net ∧ ReadsRoot s12.net value :=
  ⟨rfl,no_active,output⟩

theorem ordinary_sound (seen : ReadsRoot s12.net v) : Quot.mk Term.Beta source = Quot.mk Term.Beta v := by
  rw [← ReadsRoot.unique output seen]
  have sound : ∀ {a b n}, Schedule.Steps Term.Beta n a b → Quot.mk Term.Beta a = Quot.mk Term.Beta b := by
    intro a b n walk
    induction walk with
    | nil => rfl
    | cons one _ ih => exact (Quot.sound one).trans ih
  exact sound source_path

theorem uncovered : NativeCheckpointCoverage.covered frames = false := by decide +kernel

/-- The original ordinary clause on a second fully certified source/placement. -/
theorem ordinary_clause : source.Closed ∧
    CompleteKeySpecification.Halt OriginalD0CheckedProgress.reports placement source frames s12 ∧
    frames.length = 12 ∧ NativeCheckpointCoverage.covered frames = false ∧ ReadsRoot s12.net value ∧
    ∀ v, ReadsRoot s12.net v → Quot.mk Term.Beta source = Quot.mk Term.Beta v :=
  ⟨closed,⟨trace,no_active⟩,rfl,uncovered,output,fun _ => ordinary_sound⟩

/-- Equal run length and whole bare endpoint, not equal retained histories. -/
theorem all_schedules
    (run : Schedule.MaximalRun (Schedule.Unlabelled (Fires reader source)) s0 out) :
    ∃ u, out = some (12,u) ∧ graphOf u.net = graphOf s12.net := by
  have wf := reference_compiled_wellFormed (A := placement) (o := ann) closed
    (Schedule.Steps.nil (s := s0))
  exact CompleteKeyTerminalSchedules.all_schedules
    (OriginalD0CheckedProgress.coherent source) wf trace no_active run

end S8S10.PortOrigin.DeltaKPublicHalt
