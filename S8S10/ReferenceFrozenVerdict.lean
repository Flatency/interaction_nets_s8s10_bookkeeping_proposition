import S8S10.ReferenceCoverageVerdict

namespace S8S10.PortOrigin.ReferenceFrozenVerdict

open ThreeUseLocalDomain (source)
open ReferenceExamples (idTerm)
open EagerCopyPortConstruction (ports)
open LampingCommCriterion (reader reports)
open ReachableSourceReference (FrozenHalt)
open SourceTableSemantics (Reader Fires)

/-- The first standard contraction of `(λx. (x x) x) I` gives `(I I) I`. -/
def reduct : Term := .app (.app idTerm idTerm) idTerm

theorem step : source.nextBeta = some reduct := rfl

/-- Every source-table reader admits a whole-net halt for every closed affine
    input, with any choice of frozen application sites. -/
theorem affine_halt (R : Reader) (A : Placement) (closed : t.Closed) (aff : t.Affine) :
    ∃ fs z, Schedule.Trace (Fires R t) fs (refInit A t) z ∧
      ReferenceCertificate.stopped z.net = true := by
  obtain ⟨z,done_⟩ := AffineSchedules.halts closed aff A
  obtain ⟨⟨_,_,pre⟩,stop⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,tr,_⟩ := pre.labels
  exact ⟨fs,z,FrozenExpansionTransfer.report_trace tr (FanFree.trace (aff.fanFree A) tr).2,
    (ReferenceCertificate.stopped_iff _ _).mpr stop⟩

theorem reduct_halts (R : Reader) : FrozenHalt R reduct := by
  apply affine_halt R allLAPP ((Term.nextBeta_sound step).scoped ThreeUseLocalDomain.closed)
  simp [reduct,idTerm,Term.Affine,Compiler.lexicalSites]

/-- Inverse closure fails at the very first standard beta of this closed
    input. Its reduct has an admitted halt even for the empty reader. -/
theorem counterexample :
    ¬ LampingCommCriterion.Covered source ∧ source.nextBeta = some reduct ∧
      FrozenHalt (reader ports) reduct ∧ ¬ FrozenHalt (reader ports) source :=
  ⟨fun h => ReferenceCoverageVerdict.no_halt (h.halt (reader ports)),step,
    reduct_halts _,ReferenceCoverageVerdict.no_halt⟩

theorem not_expansion_closed : ¬ ReachableSourceReference.ExpansionClosed (reader ports) :=
  fun expands => ReferenceCoverageVerdict.no_halt (expands ThreeUseLocalDomain.closed step (reduct_halts _))

theorem not_outside_expansion : ¬ LampingCommCriterion.OutsideExpansion (reader ports) :=
  fun expands => ReferenceCoverageVerdict.no_halt
    (expands ThreeUseLocalDomain.closed counterexample.1 step (reduct_halts _))

/-- The conservative clause of the public contract already fails for a
    source whose standard reduction takes three beta steps to identity. -/
theorem not_conservative : ¬ (∀ {t v : Term}, t.Closed → t.NormalFormOf v →
    ∃ fs z, CompleteKeySpecification.Halt (reports ports) allLAPP t fs z) := by
  intro complete
  obtain ⟨fs,z,tr,stop⟩ := complete ThreeUseLocalDomain.closed ThreeUseLocalDomain.normalizes
  exact ReferenceCoverageVerdict.no_halt ⟨fs,z,tr,(ReferenceCertificate.stopped_iff
    (FixedReference.oracle false) z).mpr ((ref_terminal_iff _ _).mpr stop)⟩

/-- Flatency's needed evaluator returns identity on the same input. Every
    proposed simulation of its needed rounds with this reader would supply
    an admitted whole-net halt, for any endpoint predicate. -/
theorem needed_witness :
    ∃ has : Lamping.Lambda.HasNF (LampingProjection.encode source),
      NeededResultSpec.result ThreeUseLocalDomain.closed has = LampingProjection.encode idTerm ∧
      ∀ accept, ¬ Nonempty
        (LampingNeededExpansion.Lift (reader ports) ThreeUseLocalDomain.closed has accept) := by
  obtain ⟨has,result⟩ := (NeededResultSpec.graph_result_iff ThreeUseLocalDomain.closed).mp
    ((LampingProjection.lampingResult_iff ThreeUseLocalDomain.closed).mpr ThreeUseLocalDomain.normalizes)
  refine ⟨has,result,?_⟩
  rintro accept ⟨lift⟩
  obtain ⟨fs,z,tr,stop,_⟩ := lift.halt
  exact ReferenceCoverageVerdict.no_halt ⟨fs,z,tr,stop⟩

end S8S10.PortOrigin.ReferenceFrozenVerdict
