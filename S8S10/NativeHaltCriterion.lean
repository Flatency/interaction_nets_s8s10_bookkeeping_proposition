import S8S10.PositiveReportSupport
import S8S10.ConfirmedLampingSpec

namespace S8S10.PortOrigin.NativeHaltCriterion

open SourceReportSchedules (Reports reader Consistent Selects)
open SourceTableSemantics (Fires Justifies)
open Schedule (Trace)
open TerminalReportTables (Decisions)
open PositiveReportSupport (confirmed)
open ReachableSourceReference (closedInputs Represents)
open LampingProjection (LampingResult)

/-- Stopping is observable on the native graph even if the report relation
    is partial. Running out of justified steps does not suffice. -/
def NativeHalt (D : Reports) (A : Placement) (t : Term) (fs : List Frame) (z : RefState) : Prop :=
  Trace (Fires (reader D) t) fs (refInit A t) z ∧ NoActivePair nativeSignature z.net

theorem decisions_iff (ok : Consistent D) : Decisions D A t fs z ↔ NativeHalt D A t fs z := by
  refine ⟨fun cert => ⟨cert.paths.2,cert.terminal⟩,?_⟩
  rintro ⟨path,halt⟩
  have tr := SourceReportSchedules.canonical_trace ok path
  refine ⟨⟨_,tr⟩,halt,fun c mem => ?_⟩
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil tr c mem
  obtain ⟨ps,w,⟨k,named,h⟩,sel⟩ := SourceReportSchedules.explained path c mem
  rw [RefState.initialNet_of_steps pre] at h
  have yes : Selects D t (compileRoot A t) k c.answer := ⟨ps,w,h,sel⟩
  exact ⟨k,named,fun b => ⟨fun alt => ok alt yes,fun eq => eq ▸ yes⟩⟩

theorem covered_of_certificate (ct : t.Closed) (cert : Decisions D A t fs z) :
    SourceTableReference.Covered (reader D) A t := by
  intro gs r p n path live
  have pre := (SourceAllowedRuns.AgreesFrom.prefixes (cert.agrees ct)).mp path.steps
  obtain ⟨c,mem,k,orig,now⟩ := cert.enabled ct pre live
  obtain ⟨_,id,ok⟩ := cert.choices c mem
  cases Option.some.inj (orig.symm.trans id)
  exact ⟨c.answer,(SharedInputGraphSpec.named _ now).mpr ((RefState.initialNet_of_steps pre).symm ▸ (ok c.answer).mpr rfl)⟩

theorem no_halt_of_missing (ok : Consistent D) (ct : t.Closed)
    (path : Trace (Fires (reader D) t) gs (refInit A t) r) (live : HistoryOracle.LiveFan r p n)
    (absent : ∀ d, ¬ Justifies (reader D) t r p n d) : ¬ ∃ fs z, NativeHalt D A t fs z := by
  rintro ⟨_,_,h⟩
  obtain ⟨d,j⟩ := covered_of_certificate ct ((decisions_iff ok).mpr h) path live
  exact absent d j

/-- Reference obligations phrased solely using finite schedules, native
    active pairs and ordinary source normal forms. The source interpretation
    at a halt may retain sharing information in its observer. -/
structure Operational (D : Reports) (obs : ReferenceObservation) : Prop where
  covered : ∀ A t, t.Closed → SourceTableReference.Covered (reader D) A t
  sound : ∀ {A t fs z}, t.Closed → NativeHalt D A t fs z → ∃ v, obs.denotes z v ∧ t.NormalFormOf v
  frozen : ∀ {t v}, t.Closed → t.NormalFormOf v → ∃ fs z, NativeHalt D allLAPP t fs z

theorem coverage_iff : SourceDecisionView.Covered (reader D) closedInputs ↔
    ∀ A t, t.Closed → SourceTableReference.Covered (reader D) A t := by
  refine ⟨fun all A t ct fs r p n pre live => all ⟨A,t,ct,fs,r,p,n,pre,live⟩,?_⟩
  exact fun all s => all s.placement s.term s.allowed s.path s.live

/-- The part supplied by Lamping is the identity of the source result.
    This equivalence supplies neither coverage nor an implementation. -/
theorem operational_iff (D : Reports) (obs : ReferenceObservation) :
    CertifiedBookkeepingSpec.Reference (confirmed D) obs ↔ Operational (confirmed D) obs := by
  have ok : Consistent (confirmed D) := PositiveReportSupport.consistent D
  constructor
  · intro ref_
    refine ⟨coverage_iff.mp ref_.coverage,?_,?_⟩
    · intro A t fs z ct stop
      obtain ⟨v,h,res⟩ := ref_.sound ct ((decisions_iff ok).mpr stop)
      exact ⟨v,h,(LampingProjection.lampingResult_iff ct).mp res⟩
    · intro t v ct nf
      obtain ⟨fs,z,c⟩ := ref_.frozen ct ((LampingProjection.lampingResult_iff ct).mpr nf)
      exact ⟨fs,z,(decisions_iff ok).mp c⟩
  · intro run
    refine ⟨coverage_iff.mpr run.covered,PositiveReportSupport.reconciles D,?_,?_⟩
    · intro A t fs z ct cert
      obtain ⟨v,h,nf⟩ := run.sound ct ((decisions_iff ok).mp cert)
      exact ⟨v,h,(LampingProjection.lampingResult_iff ct).mpr nf⟩
    · intro t v ct res
      obtain ⟨fs,z,end_⟩ := run.frozen ct ((LampingProjection.lampingResult_iff ct).mp res)
      exact ⟨fs,z,(decisions_iff ok).mpr end_⟩

theorem reference_iff (D : Reports) (obs : ReferenceObservation) :
    (∃ o, Represents (reader (confirmed D)) closedInputs o ∧
      ReferenceAdequate (SourceTableReference.paired (reader (confirmed D))) o obs) ↔ Operational (confirmed D) obs :=
  (ConfirmedLampingSpec.reference_iff D obs).trans (PositiveReportSupport.reference_iff.symm.trans (operational_iff D obs))

theorem implementation_iff (D : Reports) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, Represents (reader (confirmed D)) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader (confirmed D))) o B I phys F obs) ↔
      Operational (confirmed D) obs ∧ PhysicalAddressReadback.Structural (SourceReportSchedules.completion (confirmed D)) B I ∧
        CertifiedBookkeepingSpec.Measured (confirmed D) B phys F := by
  rw [CertifiedBookkeepingSpec.specification_iff,operational_iff]

/-- For an arbitrary report family, agreement is required only at reachable
    meetings. No decision on unused keys is imposed. -/
theorem raw_operational_iff (D : Reports) (obs : ReferenceObservation) :
    CertifiedBookkeepingSpec.Reference D obs ↔
      NamedFanAgreement.Reconciles D closedInputs ∧ Operational D obs := by
  constructor
  · intro ref_
    have rep : Represents (reader D) closedInputs (SourceReportSchedules.completion D) := ReportReferenceCriteria.exact_policy ref_.coverage ref_.agreement
    refine ⟨ref_.agreement,coverage_iff.mp ref_.coverage,?_,?_⟩
    · intro A t fs z ct stop
      have cert := TerminalReportTables.decisions_of_represented rep ct ((rep ct _ _).mpr stop.1) stop.2
      obtain ⟨v,h,res⟩ := ref_.sound ct cert
      exact ⟨v,h,(LampingProjection.lampingResult_iff ct).mp res⟩
    · intro t v ct nf
      obtain ⟨fs,z,cert⟩ := ref_.frozen ct ((LampingProjection.lampingResult_iff ct).mpr nf)
      exact ⟨fs,z,cert.paths.2,cert.terminal⟩
  · rintro ⟨agreement,run⟩
    have coverage := coverage_iff.mpr run.covered
    have rep : Represents (reader D) closedInputs (SourceReportSchedules.completion D) := ReportReferenceCriteria.exact_policy coverage agreement
    refine ⟨coverage,agreement,?_,?_⟩
    · intro A t fs z ct cert
      obtain ⟨v,h,nf⟩ := run.sound ct ⟨cert.paths.2,cert.terminal⟩
      exact ⟨v,h,(LampingProjection.lampingResult_iff ct).mpr nf⟩
    · intro t v ct res
      obtain ⟨fs,z,path,halt⟩ := run.frozen ct ((LampingProjection.lampingResult_iff ct).mp res)
      exact ⟨fs,z,TerminalReportTables.decisions_of_represented rep ct ((rep ct _ _).mpr path) halt⟩

theorem raw_reference_iff (D : Reports) (obs : ReferenceObservation) :
    (∃ o, Represents (reader D) closedInputs o ∧ ReferenceAdequate (SourceTableReference.paired (reader D)) o obs) ↔
      NamedFanAgreement.Reconciles D closedInputs ∧ Operational D obs :=
  (ResidualCutStandard.exact_reference_iff D obs).trans (NeededResultSpec.reference_iff.symm.trans (raw_operational_iff D obs))

theorem consistent_reference_iff (ok : Consistent D) (obs : ReferenceObservation) :
    (∃ o, Represents (reader D) closedInputs o ∧ ReferenceAdequate (SourceTableReference.paired (reader D)) o obs) ↔
      Operational D obs := by
  have reconcile : NamedFanAgreement.Reconciles D closedInputs := by
    refine NamedFanAgreement.of_unique (D := D) (P := closedInputs) ?_ (fun h => h)
    intro s a b l r
    obtain ⟨_,_,⟨k,id,_⟩,_⟩ := (show Justifies _ _ _ _ _ _ from l)
    exact ok ((SharedInputGraphSpec.named _ id).mp l) ((SharedInputGraphSpec.named _ id).mp r)
  exact (raw_reference_iff D obs).trans ⟨And.right,fun run => ⟨reconcile,run⟩⟩

theorem raw_implementation_iff (D : Reports) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, Represents (reader D) closedInputs o ∧ MeetsSpec (SourceTableReference.paired (reader D)) o B I phys F obs) ↔
      (NamedFanAgreement.Reconciles D closedInputs ∧ Operational D obs) ∧
        PhysicalAddressReadback.Structural (SourceReportSchedules.completion D) B I ∧
        CertifiedBookkeepingSpec.Measured D B phys F := by
  rw [CertifiedBookkeepingSpec.specification_iff,raw_operational_iff]

/-- A single admitted whole-net halt suffices for *every* maximal schedule.
    The observer may read the history, so equality of terminal graphs alone
    would be insufficient to justify the final assertion about observations. -/
theorem all_schedules (contract : NamedFanAgreement.Reconciles D closedInputs ∧ Operational D obs)
    (ct : t.Closed) (stop : NativeHalt D A t fs z)
    (run : Schedule.MaximalRun (Schedule.Unlabelled (Fires (reader D) t)) (refInit A t) out) :
    ∃ u v, out = some (fs.length,u) ∧ graphOf u.net = graphOf z.net ∧ t.NormalFormOf v ∧
      (∀ w, obs.denotes u w ↔ w = v) ∧ (∀ w, obs.denotes z w ↔ w = v) := by
  have rep : Represents (reader D) closedInputs (SourceReportSchedules.completion D) := ReportReferenceCriteria.exact_policy (coverage_iff.mpr contract.2.covered) contract.1
  have cert := TerminalReportTables.decisions_of_represented rep ct ((rep ct _ _).mpr stop.1) stop.2
  obtain ⟨u,fin,eq⟩ := cert.maximal ct run
  subst out
  have mapped := (SourceAllowedRuns.AgreesFrom.maximal (cert.agrees ct)).mp run
  have native : NoActivePair nativeSignature u.net := by
    cases mapped with
    | finite _ terminal => exact (ref_terminal_iff _ _).mp terminal
  cases run with
  | finite pre _ =>
    obtain ⟨gs,path,_⟩ := pre.labels
    obtain ⟨a,ra,na⟩ := contract.2.sound ct (show NativeHalt D A t gs u from ⟨path,native⟩)
    obtain ⟨b,rb,nb⟩ := contract.2.sound ct stop
    cases na.unique nb
    exact ⟨u,a,rfl,eq,na,fun w => ⟨fun h => obs.unique h ra,fun e => e ▸ ra⟩,
      fun w => ⟨fun h => obs.unique h rb,fun e => e ▸ rb⟩⟩

/-- No prior proof of normalization is supplied. A native halt and the
    reference contract give an upstream graph whose variable-to-binder
    answers agree with the observed term at every source address. -/
theorem halt_binders (contract : NamedFanAgreement.Reconciles D closedInputs ∧ Operational D obs)
    (ct : t.Closed) (stop : NativeHalt D A t fs z) :
    ∃ (has : Lamping.Lambda.HasNF (LampingProjection.encode t)) (v : Term), obs.denotes z v ∧
      ∀ p b, LampingProjection.AccessBinds (LampingNeededCertificate.target ct has).net (.inl ()) p b ↔
        Source.binderAt v p = some b := by
  have ref_ := (raw_operational_iff D obs).mpr contract
  have rep : Represents (reader D) closedInputs (SourceReportSchedules.completion D) :=
    ReportReferenceCriteria.exact_policy ref_.coverage ref_.agreement
  apply NeededResultSpec.terminal_binders (NeededResultSpec.reference_iff.mp ref_) ct
  exact TerminalReportTables.decisions_of_represented rep ct ((rep ct _ _).mpr stop.1) stop.2

/-- Only the conservative translation is asked to halt if a source normal
    form exists. Every maximal schedule then returns that very normal form. -/
theorem conservative_schedules (contract : NamedFanAgreement.Reconciles D closedInputs ∧ Operational D obs)
    (ct : t.Closed) (nf : t.NormalFormOf v) :
    ∃ n, ∀ {out}, Schedule.MaximalRun (Schedule.Unlabelled (Fires (reader D) t)) (refInit allLAPP t) out →
      ∃ u, out = some (n,u) ∧ ∀ w, obs.denotes u w ↔ w = v := by
  obtain ⟨fs,z,stop⟩ := contract.2.frozen ct nf
  refine ⟨fs.length,fun run => ?_⟩
  obtain ⟨u,a,eq,_,nf',root,_⟩ := all_schedules contract ct stop run
  exact ⟨u,eq,nf'.unique nf ▸ root⟩

end S8S10.PortOrigin.NativeHaltCriterion
