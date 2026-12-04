import S8S10.GroupedBindingAgreement
import S8S10.SourceTableReference
import S8S10.SourceReadJoin

namespace S8S10.PortOrigin.GroupedSourceMachine

open Schedule (Trace Steps)
open SourceTableSemantics (Reader Compatible)
open FrontCopyFanHistory (compareRequests)

abbrev Read : Reader := SourceTableSemantics.union SourceBindingAgreement.Read GroupedForkRead.Read
abbrev Fires := SourceTableSemantics.Fires Read

/-- The source tables alone exclude contradictory choices, including at
    a root fork recognized by both readers. -/
theorem coherent : SourceTableReference.Coherent Read := by
  rintro t r p n a b live ⟨xs,one,left,pick⟩ ⟨ys,two,right,other⟩
  exact Option.some.inj (pick.symm.trans
    ((GroupedBindingAgreement.agreement rfl live live rfl rfl left right).2.trans other))

theorem compatible : Compatible Read := by
  apply SourceReadJoin.compatible.union
  exact {
    agrees := GroupedForkRead.agrees
    named := fun _ _ h _ => GroupedForkRead.named h
    transport := fun _ pre other live there pos neg =>
      (GroupedForkRead.read_congr ((RefState.initialNet_steps pre).trans (RefState.initialNet_steps other).symm)
        live there pos neg).mp
  }

theorem old_trace (tr : Trace (SourceReadMachine.Fires t) fs r u) : Trace (Fires t) fs r u :=
  SourceTableSemantics.mono_trace (P := SourceBindingAgreement.Read) (Q := Read) (fun h => Or.inl h) tr

theorem of_grouped (edge : RefFire o r f u)
    (evidence : ∀ b, f.action.pairing = some b →
      ∃ xs rows, GroupedForkRead.Read t r f.positiveId f.negativeId xs rows ∧ BindingChoice.select rows = some b) :
    Fires t r f u := by
  apply SourceTableSemantics.of_justified edge
  intro b fan
  obtain ⟨xs,rows,read,pick⟩ := evidence b fan
  exact ⟨xs,rows,Or.inr read,pick⟩

theorem join (ct : t.Closed) (history : Trace (Fires t) hs (refInit A t) s)
    (left : Trace (Fires t) xs s r) (right : Trace (Fires t) ys s u) :
    ∃ fs gs r' u', Trace (Fires t) fs r r' ∧ Trace (Fires t) gs u u' ∧
      graphOf (ProducerHistoryMachine.decode r') = graphOf (ProducerHistoryMachine.decode u') ∧
      (ProducerScheduleCoverage.events s.past (xs ++ fs)).Perm (ProducerScheduleCoverage.events s.past (ys ++ gs)) ∧
      fs.length ≤ ys.length ∧ gs.length ≤ xs.length ∧
      SourceTableSemantics.Mirrors Read t r fs s ys ∧ SourceTableSemantics.Mirrors Read t u gs s xs :=
  SourceTableSemantics.join compatible ct history left right

end S8S10.PortOrigin.GroupedSourceMachine
