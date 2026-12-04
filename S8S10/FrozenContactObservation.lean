import S8S10.SparseReferenceSchedules

namespace S8S10.PortOrigin.FrozenContactObservation

open SourceReportSchedules (Reports Selects reader)
open SourceTableSemantics (Fires)
open Schedule (Trace)
open GroupedSelfLive (src closed nf)
open GroupedConservativeAudit (g seed atStep frames first)
open GroupedConservativeGap (pair missing)
open FrozenSevenContacts (Site name answer)
open FrozenSevenContacts.Alternative (bit)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
open ProducerBindingTransport (key)

/-- Only these five sites are held fixed. The reader may behave
    arbitrarily on other inputs and every other key of this input. -/
def Earlier (D : Reports) := (∀ d, Selects D src g first d ↔ d = false) ∧
  ∀ w d, Selects D src g (pair w) d ↔ d = true

private def previous : List (Option ProducerBindingTransport.Key × Bool) :=
  [(some first,false),(some (pair .left),true),(some (pair .right),true),(some (pair .nested),true)]

private theorem earlier_path (ready : Earlier D) : Trace (Fires (reader D) src) (frames 39) seed (atStep 39) := by
  apply SourceTableSemantics.realize (GroupedConservativeAudit.raw 39)
  have seq : (TraceSourceJoin.contacts [] (frames 39)).map GroupedResidualCertificate.entry = previous := by decide +kernel
  intro c mem
  obtain ⟨_,start⟩ := TraceSourceJoin.reached .nil (GroupedConservativeAudit.raw 39) c mem
  have hit := List.mem_map_of_mem (f := GroupedResidualCertificate.entry) mem
  change GroupedResidualCertificate.entry c ∈ (TraceSourceJoin.contacts [] (frames 39)).map GroupedResidualCertificate.entry at hit
  rw [seq] at hit
  have evidence : ∃ k, (key c.state c.positive c.negative,c.answer).1 = some k ∧ Selects D src g k c.answer := by
    change (key c.state c.positive c.negative,c.answer) ∈ previous at hit
    simp only [previous,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with ⟨named,b⟩ | ⟨named,b⟩ | ⟨named,b⟩ | ⟨named,b⟩
    · exact ⟨_,named,(ready.1 _).mpr b⟩
    all_goals exact ⟨_,named,(ready.2 _ _).mpr b⟩
  obtain ⟨k,named,sel⟩ := evidence
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps start]
  exact sel

/-- The native terminal observation independently checks the answer of
    the source incidence experiment. No off-domain preservation of
    earlier raw reports, and no global source-reader consistency, needed. -/
theorem two_iff (ready : Earlier D) :
    (SourceTableReference.Covered (reader D) allLAPP src ∧ FrozenSevenContacts.Correct D) ↔
    ∀ side d, Selects D src g (missing side) d ↔ d = true := by
  constructor
  · rintro ⟨cover,correct⟩
    have available (side : Bool) : ∃ d, Selects D src g (missing side) d := by
      obtain ⟨d,hit⟩ := cover (earlier_path ready) (GroupedConservativeGap.both_live side)
      rw [SharedInputGraphSpec.named _ (GroupedConservativeGap.same_state side),
        RefState.initialNet_of_steps (GroupedConservativeAudit.raw 39).steps] at hit
      exact ⟨d,hit⟩
    have joint {l r} (left : Selects D src g (missing false) l) (right : Selects D src g (missing true) r) : l = true ∧ r = true := by
      apply Bool.and_eq_true_iff.mp
      cases e : l && r with
      | true => rfl
      | false =>
        have picks : ∀ s, Selects D src g (name s) (bit l r s) := by
          intro s
          cases s with
          | first => exact (ready.1 _).mpr rfl
          | window w => exact (ready.2 w _).mpr rfl
          | missing side => cases side with | false => exact left | true => exact right
        obtain ⟨_,z,fin,v,seen,_⟩ := correct (FrozenSevenContacts.Alternative.maximal_of_picks (l := l) (r := r) picks)
        have eq : FrozenSevenContacts.Alternative.stop l r = z := (Prod.mk.inj (Option.some.inj fin)).2
        exact (FrozenSevenContacts.Alternative.no_denotation e v (eq.symm ▸ seen)).elim
    obtain ⟨l,left⟩ := available false
    obtain ⟨r,right⟩ := available true
    obtain ⟨rfl,rfl⟩ := joint left right
    intro side d
    cases side with
    | false => exact ⟨fun h => (joint (l := d) (r := true) h right).1,by rintro rfl; exact left⟩
    | true => exact ⟨fun h => (joint (l := true) (r := d) left h).2,by rintro rfl; exact right⟩
  · intro two
    have choices : FrozenSevenContacts.Choices D := by
      intro s d
      cases s with
      | first => exact ready.1 _
      | window w => exact ready.2 w d
      | missing side => exact two side d
    refine ⟨FrozenSevenContacts.covered choices,fun path => ?_⟩
    obtain ⟨z,fin,_,_,root⟩ := FrozenSevenContacts.maximal choices path
    have nf_ := (LampingProjection.lampingResult_iff closed).mpr GroupedSelfLive.normalized
    exact ⟨61,z,fin,nf,(root _).mpr nf_,nf_⟩

end S8S10.PortOrigin.FrozenContactObservation
