import S8S10.SourceReadMachine
import S8S10.SourceTableJoin

namespace S8S10.PortOrigin.SourceReadJoin

open Schedule (Trace Steps)
open SourceReadMachine (Fires)
open ProducerScheduleCoverage (events)
open SourceBindingAgreement (Read)

theorem compatible : SourceTableSemantics.Compatible Read where
  agrees ct pre read select := SourceReadMachine.agrees ct pre ⟨_,_,read,select⟩
  named := by
    intro A t k r p n xs rows b ct pre read select
    have hit := (SourceReadMachine.bounded_iff (m := xs.length) ct pre).mpr
      ⟨xs,rows,Nat.le_refl _,read,select⟩
    exact (SingleIdentityScheduleAudit.valid _).named (c := ⟨r,p,n,b⟩) (RefState.source_of_steps ct pre) hit
  transport ct pre other live there pos neg :=
    (SourceBindingAgreement.read_congr ((RefState.initialNet_steps pre).trans (RefState.initialNet_steps other).symm)
      live there pos neg).mp

abbrev Mirrors := SourceTableSemantics.Mirrors Read
abbrev Step (t : Term) := Schedule.Unlabelled (Fires t)

theorem join (ct : t.Closed) (history : Trace (Fires t) hs (refInit A t) s)
    (left : Trace (Fires t) xs s r) (right : Trace (Fires t) ys s u) :
    ∃ fs gs r' u', Trace (Fires t) fs r r' ∧ Trace (Fires t) gs u u' ∧
      graphOf (ProducerHistoryMachine.decode r') = graphOf (ProducerHistoryMachine.decode u') ∧
      (events s.past (xs ++ fs)).Perm (events s.past (ys ++ gs)) ∧
      fs.length ≤ ys.length ∧ gs.length ≤ xs.length ∧
      Mirrors t r fs s ys ∧ Mirrors t u gs s xs :=
  SourceTableSemantics.join compatible ct history left right

theorem complete_prefix (ct : t.Closed) (history : Trace (Fires t) hs (refInit A t) s)
    (done_ : Trace (Fires t) xs s r) (halt : Schedule.Terminal (Step t) r)
    (other : Trace (Fires t) ys s u) :
    ∃ gs v, Trace (Fires t) gs u v ∧ ys.length + gs.length = xs.length ∧
      graphOf (ProducerHistoryMachine.decode v) = graphOf (ProducerHistoryMachine.decode r) ∧
      (events s.past xs).Perm (events s.past (ys ++ gs)) ∧ Mirrors t u gs s xs :=
  SourceTableSemantics.complete_prefix compatible ct history done_ halt other

theorem maximal (ct : t.Closed) (history : Trace (Fires t) hs (refInit A t) s)
    (done_ : Trace (Fires t) xs s r) (halt : Schedule.Terminal (Step t) r)
    (run : Schedule.MaximalRun (Step t) s out) :
    ∃ u ys, out = some (xs.length,u) ∧ Trace (Fires t) ys s u ∧
      graphOf (ProducerHistoryMachine.decode u) = graphOf (ProducerHistoryMachine.decode r) ∧
      (events s.past xs).Perm (events s.past ys) :=
  SourceTableSemantics.maximal compatible ct history done_ halt run

end S8S10.PortOrigin.SourceReadJoin
