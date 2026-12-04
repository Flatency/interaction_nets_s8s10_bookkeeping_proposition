import S8S10.GroupedSourceMachine
import S8S10.GroupedOperandRead
import S8S10.SourceTableProblem

namespace S8S10.PortOrigin.ExtendedSourceMachine

open SourceTableSemantics (Reader Compatible)
open Schedule (Trace)

abbrev Read : Reader := SourceTableSemantics.union GroupedSourceMachine.Read GroupedOperandRead.Read
abbrev Fires := SourceTableSemantics.Fires Read

theorem compatible : Compatible Read := GroupedSourceMachine.compatible.union GroupedOperandRead.compatible

private theorem cross_choice (prior : GroupedSourceMachine.Read t r p n xs one)
    (operand : GroupedOperandRead.Read t r p n ys two) : BindingChoice.select one = BindingChoice.select two := by
  rcases prior with old | group
  · exact (GroupedOperandRead.old_choice operand old).trans (GroupedOperandRead.select operand).symm
  · exact (GroupedOperandRead.not_grouped operand group).elim

/-- A disagreement on the bit cannot be resolved by choosing a different
    reader or a different script. At an overlap the two selections agree. -/
theorem coherent : SourceTableReference.Coherent Read := by
  rintro t r p n a b live ⟨xs,one,h,sel⟩ ⟨ys,two,l,pick⟩
  rcases h with old | op <;> rcases l with other | rhs
  · exact GroupedSourceMachine.coherent live ⟨xs,one,old,sel⟩ ⟨ys,two,other,pick⟩
  · exact Option.some.inj (sel.symm.trans ((cross_choice old rhs).trans pick))
  · exact Option.some.inj (sel.symm.trans ((cross_choice other op).symm.trans pick))
  · exact Option.some.inj (sel.symm.trans ((GroupedOperandRead.select op).trans ((GroupedOperandRead.select rhs).symm.trans pick)))

theorem prior_trace (path : Trace (GroupedSourceMachine.Fires t) fs r u) : Trace (Fires t) fs r u :=
  SourceTableSemantics.mono_trace (P := GroupedSourceMachine.Read) (Q := Read) (fun h => Or.inl h) path

theorem of_operand (edge : RefFire o r f u)
    (evidence : ∀ b, f.action.pairing = some b →
      ∃ xs rows, GroupedOperandRead.Read t r f.positiveId f.negativeId xs rows ∧ BindingChoice.select rows = some b) :
    Fires t r f u := by
  apply SourceTableSemantics.of_justified edge
  intro b fan
  obtain ⟨xs,rows,read,sel⟩ := evidence b fan
  exact ⟨xs,rows,Or.inr read,sel⟩

/-- The public FAN decision uses source existence alone. This equivalence
    holds even on inputs on which some later active pair lacks a table. -/
theorem public_prefix (ct : t.Closed) :
    Trace (Fires t) fs (refInit A t) u ↔ ∀ fallback,
      Trace (RefFire (SourcePrefixReplay.completeWith (SourceTableReference.answer Read) fallback)) fs (refInit A t) u :=
  (SourceTableReference.every_completion_iff coherent ct).symm

end S8S10.PortOrigin.ExtendedSourceMachine
