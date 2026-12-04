import S8S10.DiscardedArgumentReference
import S8S10.GroupedChurchCounterexample

namespace S8S10.PortOrigin.DiscardedChurchExample

open GroupedChurchCounterexample (two)
open ReferenceExamples (omega)
open CompleteKeyReference (Reports reader)
open DiscardedSourceHistories (program)
open Schedule (MaximalRun Unlabelled)

private abbrev o := FixedReference.oracle false
private abbrev root := refInit allLAPP two
private theorem body_count : (ReferenceDriver.finish? o 10 root).map (fun s => s.past.length) = some 10 := by
  decide +kernel

/-- The body duplicates a bound variable and the operand is Omega.
    Independently of any table of fan answers the whole net stops after 23
    interactions, counting each eraser, and the root denotes Church two. -/
theorem result (D : Reports) (run : MaximalRun (Unlabelled (SourceTableSemantics.Fires (reader D) (program two omega)))
    (refInit allLAPP (program two omega)) out) : ∃ z, out = some (23,z) ∧ ReadsRoot z.net two := by
  have cb : two.Closed := GroupedChurchCounterexample.closed.1
  have ca : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  have normal : two.normal = true := rfl
  obtain ⟨finish,found,ten⟩ := Option.map_eq_some_iff.mp body_count
  obtain ⟨⟨_,_,path⟩,stop⟩ := ReferenceDriver.sound found
  obtain ⟨fs,trace,_⟩ := path.labels
  have len : fs.length = 10 := by
    have same := congrArg List.length (FixedReference.past_of_trace trace)
    simpa [root,refInit,ten] using same.symm
  have plain : ∀ f ∈ fs, f.action.pairing = none := fun f mem =>
    (show ∀ ac ∈ ConservativeCopyBound.normalActions, ac.pairing = none by decide) _ (ConservativeCopyBound.normal_actions cb normal trace f mem)
  have body := IdentityOperandTransport.FanFreeResult.of_trace (compileRoot_wellFormed allLAPP _ cb)
    trace stop plain ((NormalInputReadback.terminal_iff cb normal path stop).mpr rfl)
  rw [len] at body
  exact DiscardedArgumentReference.all_schedules D cb ca body run

end S8S10.PortOrigin.DiscardedChurchExample
