import S8S10.TerminalReportDriver

namespace S8S10.PortOrigin.CertifiedBookkeepingSpec

open TerminalReportTables (Decisions HasTerminalCertificates)
open SourceReportSchedules (Reports reader completion)
open ReachableSourceReference (Represents closedInputs)
open LampingProjection (LampingResult)
open Schedule (Trace Terminal)

/-- Every certified whole-net halt has a root result supported by the
    upstream Lamping semantics, including for mixed APP/LAPP placement. -/
def Sound (D : Reports) (obs : ReferenceObservation) : Prop :=
  ∀ {A t fs z}, t.Closed → Decisions D A t fs z → ∃ v, obs.denotes z v ∧ LampingResult t v

/-- Applying this to every certified endpoint already proves stability
    for a functional observer. Stable readback is not an extra hypothesis
    of the certificate formulation. -/
theorem stable (rep : Represents (reader D) closedInputs (completion D)) (correct : Sound D obs) :
    ReportReferenceCriteria.Stable D obs := by
  intro A t fs gs r s ct left haltL right haltR v
  obtain ⟨a,ra,na⟩ := correct ct (TerminalReportTables.decisions_of_represented rep ct ((rep ct _ _).mpr left) haltL)
  obtain ⟨b,rb,nb⟩ := correct ct (TerminalReportTables.decisions_of_represented rep ct ((rep ct _ _).mpr right) haltR)
  have eq := ((LampingProjection.lampingResult_iff ct).mp na).unique ((LampingProjection.lampingResult_iff ct).mp nb)
  cases eq
  exact ⟨fun read => obs.unique ra read ▸ rb,fun read => obs.unique rb read ▸ ra⟩

structure Reference (D : Reports) (obs : ReferenceObservation) : Prop where
  coverage : SourceDecisionView.Covered (reader D) closedInputs
  agreement : NamedFanAgreement.Reconciles D closedInputs
  sound : Sound D obs
  frozen : HasTerminalCertificates D

theorem reference_iff : ReportReferenceCriteria.Checks D obs ↔ Reference D obs := by
  constructor
  · intro h
    have rep : Represents (reader D) closedInputs (completion D) := ReportReferenceCriteria.exact_policy h.coverage h.agreement
    exact ⟨h.coverage,h.agreement,(TerminalReportTables.roots_iff rep h.stable).mp h.roots,
      (TerminalReportTables.frozen_iff rep).mp h.frozen⟩
  · intro h
    have rep : Represents (reader D) closedInputs (completion D) := ReportReferenceCriteria.exact_policy h.coverage h.agreement
    have roots : ReportReferenceCriteria.Stable D obs := stable rep h.sound
    exact ⟨h.coverage,h.agreement,roots,(TerminalReportTables.roots_iff rep roots).mpr h.sound,
      (TerminalReportTables.frozen_iff rep).mpr h.frozen⟩

theorem halts_iff (rep : Represents (reader D) closedInputs (completion D)) (ct : t.Closed) :
    (∃ fuel r, ReferenceDriver.finish? (completion D) fuel (refInit A t) = some r) ↔ ∃ fs z, Decisions D A t fs z := by
  constructor
  · rintro ⟨_,_,found⟩
    obtain ⟨⟨_,_,pre⟩,end_⟩ := ReferenceDriver.sound found
    obtain ⟨_,tr,_⟩ := pre.labels
    exact ⟨_,_,TerminalReportTables.decisions_of_represented rep ct tr ((ref_terminal_iff _ _).mp end_)⟩
  · rintro ⟨_,_,cert⟩
    obtain ⟨_,found,_⟩ := cert.driver ct
    exact ⟨_,_,found⟩

/-- The antecedent supplies a finite semantic witness. No witness-search
    work is charged to the local machine. Its initial managers, physical
    interactions and allocations retain exactly the public accounting. -/
def Measured (D : Reports) (B : Implementation L M) (phys : Observer L M) (F : Cost.Bound) : Prop :=
  ∀ A t (ct : t.Closed), (∃ fs z, Decisions D A t fs z) →
    ∃ cs h, Trace (LiveFire B) cs (start B A t ct) h ∧ Terminal (RunStep B) h ∧
      (∀ v, phys h.val v ↔ LampingResult t v) ∧
      Cost.work (managerCount (B.initial A t)) cs ≤ F (compileRoot A t).nodes.length (cs.filterMap Charge.commit).length

theorem measured_iff (rep : Represents (reader D) closedInputs (completion D)) :
    ReportBookkeepingProblem.Measured D B phys F ↔ Measured D B phys F :=
  ⟨fun old A t ct h => old A t ct ((halts_iff rep ct).mpr h),fun now A t ct h => now A t ct ((halts_iff rep ct).mp h)⟩

/-- An equivalent formulation of the original specification for any
    source reports and any supplied cost bound. No machine, global fan
    classification or certificate generator is obtained for free. -/
theorem specification_iff (D : Reports) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, Represents (reader D) closedInputs o ∧ MeetsSpec (SourceTableReference.paired (reader D)) o B I phys F obs) ↔
      Reference D obs ∧ PhysicalAddressReadback.Structural (completion D) B I ∧ Measured D B phys F := by
  rw [ReportBookkeepingProblem.specification_iff]
  constructor
  · rintro ⟨h,sim,cost⟩
    exact ⟨reference_iff.mp h,sim,(measured_iff (ReportReferenceCriteria.exact_policy h.coverage h.agreement)).mp cost⟩
  · rintro ⟨h,sim,cost⟩
    exact ⟨reference_iff.mpr h,sim,(measured_iff (ReportReferenceCriteria.exact_policy h.coverage h.agreement)).mpr cost⟩

end S8S10.PortOrigin.CertifiedBookkeepingSpec
