import S8S10.InputGraphSpineBindings
import S8S10.ReportBookkeepingProblem

namespace S8S10.PortOrigin.SharedInputGraphSpec

open SourceReportSchedules (Reports reader Selects)
open DescendantWindowSpec (add)
open ProducerBindingTransport (key)
open SourceTableSemantics (Justifies)
open ReachableSourceReference (Represents closedInputs)

/-- All evidence is admitted; there is no decoder priority or default
    choice. All three readers use the same original graph for binding queries. -/
def computed := add InputGraphMeetingSpec.computed (add InputGraphSpineBindings.computed InputGraphSocketBindings.computed)
def source := add InputGraphMeetingSpec.source (add InputGraphSpineBindings.source InputGraphSocketBindings.source)

theorem reports_iff (ct : t.Closed) : computed t g k xs w ↔ source t g k xs w := by
  simp only [computed,source,add,InputGraphMeetingSpec.reports_iff ct,InputGraphSpineBindings.reports_iff ct,
    InputGraphSocketBindings.reports_iff ct]

theorem selects_add (D R : Reports) : Selects (add D R) t g k b ↔ Selects D t g k b ∨ Selects R t g k b := by
  constructor
  · rintro ⟨xs,w,one | two,sel⟩
    · exact Or.inl ⟨xs,w,one,sel⟩
    · exact Or.inr ⟨xs,w,two,sel⟩
  · rintro (⟨xs,w,one,sel⟩ | ⟨xs,w,two,sel⟩)
    · exact ⟨xs,w,Or.inl one,sel⟩
    · exact ⟨xs,w,Or.inr two,sel⟩

theorem named (D : Reports) (id : key r p n = some k) :
    Justifies (reader D) t r p n b ↔ Selects D t r.initialNet k b := by
  simp only [Justifies,Selects,reader,id,Option.some.injEq,exists_eq_left']

/-- If both the compiler spine and the earlier reader can describe a
    meeting, neither an additional source script nor the second derivation
    can change any entry of its four marked lists. -/
theorem overlap (ct : t.Closed) (a : InputGraphSpineBindings.computed t (compileRoot A t) k xs w)
    (b : InputGraphMeetingSpec.computed t (compileRoot A t) k ys v) : w = v := by
  have yes := ((InputGraphSpineBindings.reports_iff ct).mp a).1
  obtain ⟨z,name,_⟩ := (Option.any_eq_true ..).mp yes
  rcases (InputGraphMeetingSpec.reports_iff ct).mp b with group | child
  · obtain ⟨_,_,_,hit,_⟩ := group
    rw [CommForkSpecification.disjoint name] at hit
    contradiction
  · obtain ⟨par,side,_,hit,_⟩ := child
    obtain ⟨_,eq⟩ := (CopiedFanWindow.reports_iff A ct hit).mp ((InputGraphMeetingSpec.on_residual ct hit).mp b)
    exact (InputGraphSpineBindings.determined ct a).trans eq.symm

theorem acceptance_iff (other : Reports) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    let G := add computed other
    let S := add source other
    (∃ o, Represents (reader G) closedInputs o ∧ MeetsSpec (SourceTableReference.paired (reader G)) o B I phys F obs) ↔
      ReportReferenceCriteria.Checks S obs ∧ PhysicalAddressReadback.Structural (SourceReportSchedules.completion S) B I ∧
      ReportBookkeepingProblem.Measured S B phys F := by
  dsimp only
  apply Iff.trans _ (ReportBookkeepingProblem.specification_iff _ obs B I phys F)
  apply exists_congr
  intro o
  have eq {t : Term} (ct : t.Closed) : reader (add computed other) t = reader (add source other) t := by
    funext r p n xs w
    simp only [reader,add,reports_iff ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun ct => eq ct),
    LampingCheckpointWires.transfer_closed (fun ct => (eq ct).symm)⟩

end S8S10.PortOrigin.SharedInputGraphSpec
