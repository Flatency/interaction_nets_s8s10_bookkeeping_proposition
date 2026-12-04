import S8S10.BinderPortExposure

namespace S8S10.PortOrigin.BinderPortAdmission

open SourceReportSchedules (Reports reader Selects Consistent)
open ProducerBindingTransport (key)
open BinderPortExposure (Exposed predict)
open SourceTableSemantics (Fires Justifies)
open ReachableSourceReference (Represents closedInputs)
open SourceDecisionView (Inputs Site Covered)
open BindingChoice (select)
open Schedule (Trace Steps Unlabelled MaximalRun)

def reports : Reports := fun t g k xs w => predict t g k = some w ∧ Exposed t g k xs

theorem consistent : Consistent reports := by
  rintro _ _ _ _ _ ⟨_,_,⟨pred,_⟩,one⟩ ⟨_,_,⟨pred',_⟩,two⟩
  cases Option.some.inj (pred.symm.trans pred')
  exact Option.some.inj (one.symm.trans two)

theorem witnessed (ct : t.Closed) (hit : predict t g k = some rows) :
    reports t g k xs w ↔ BinderSocketSeparation.reports t g k xs w := by
  rw [BinderPortExposure.exact ct hit]
  change (predict t g k = some w ∧ _) ↔ _
  simp [hit,eq_comm,and_comm]

/-- A condition on the *partial reader's own* live pairs. Success requires
    three separate facts: the decoded table, its geometric exposure, and an
    inhabited choice. None is inferred merely from the other two. -/
def Coverage (P : Inputs) : Prop := ∀ s : Site (reader reports) P,
  ∃ k rows xs, key s.state s.positive s.negative = some k ∧
    predict s.term s.state.initialNet k = some rows ∧ Exposed s.term s.state.initialNet k xs ∧
    (select rows).isSome = true

theorem coverage_iff : Coverage P ↔ Covered (reader reports) P := by
  constructor
  · intro all s
    obtain ⟨k,w,xs,id,pred,geom,has⟩ := all s
    obtain ⟨d,pick⟩ := Option.isSome_iff_exists.mp has
    exact ⟨d,xs,w,⟨k,id,pred,geom⟩,pick⟩
  · intro cov s
    obtain ⟨d,xs,w,⟨k,id,pred,geom⟩,pick⟩ := cov s
    exact ⟨k,w,xs,id,pred,geom,Option.isSome_iff_exists.mpr ⟨_,pick⟩⟩

theorem agrees_at (ct : t.Closed) (id : key r p n = some k) (hit : predict t r.initialNet k = some rows) :
    Justifies (reader BinderSocketBirth.combined) t r p n d ↔ Justifies (reader reports) t r p n d := by
  simp only [SharedInputGraphSpec.named _ id,Selects]
  apply exists_congr; intro ps
  apply exists_congr; intro w
  apply and_congr_left; intro pick
  exact (BinderSocketSeparation.decisive_iff ct pick).symm.trans (witnessed ct hit).symm

/-- Even a missing exposure or an inconclusive table is preserved if the
    syntax check succeeds. Coverage below is just one way to supply its
    domain on the reachable sites; no check on arbitrary raw graphs. -/
theorem from_domain (ct : t.Closed) (domain_ : ∀ {n r p q},
    Steps (Unlabelled (Fires (reader reports) t)) n (refInit A t) r → HistoryOracle.LiveFan r p q →
      ∃ k w, key r p q = some k ∧ predict t r.initialNet k = some w) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires (reader BinderSocketBirth.combined) t) (Fires (reader reports) t) := by
  intro m r pre f s
  apply and_congr_right
  rintro ⟨o,edge⟩
  apply forall_congr'; intro d
  apply forall_congr'; intro bit
  obtain ⟨k,w,id,pred⟩ := domain_ pre (SourcePrefixReplay.fan_active edge bit)
  exact agrees_at ct id pred

theorem schedules (cov : Coverage P) (allowed : P A t) (ct : t.Closed) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires (reader BinderSocketBirth.combined) t) (Fires (reader reports) t) := by
  apply from_domain ct
  intro n r p q pre live
  obtain ⟨fs,tr,_⟩ := pre.labels
  let s : Site (reader reports) P := ⟨A,t,allowed,fs,r,p,q,tr,live⟩
  obtain ⟨k,w,_,id,pred,_⟩ := cov s
  exact ⟨k,w,id,pred⟩

theorem maximal (cov : Coverage P) (allowed : P A t) (ct : t.Closed) :
    MaximalRun (Unlabelled (Fires (reader BinderSocketBirth.combined) t)) (refInit A t) out ↔
    MaximalRun (Unlabelled (Fires (reader reports) t)) (refInit A t) out :=
  SourceAllowedRuns.AgreesFrom.maximal (schedules cov allowed ct)

/-- The other three fields of the reference specification keep their usual
    meaning. For this reader agreement follows from source geometry. -/
theorem reference_iff :
    NeededResultSpec.Reference reports obs ↔ Coverage closedInputs ∧
      (∀ {A t fs z} (ct : t.Closed), TerminalReportTables.Decisions reports A t fs z →
        ∃ (h : Lamping.Lambda.HasNF (LampingProjection.encode t)) (v : Term),
          obs.denotes z v ∧ NeededResultSpec.result ct h = LampingProjection.encode v) ∧
      (∀ {t : Term}, t.Closed → Lamping.Lambda.HasNF (LampingProjection.encode t) →
        ∃ fs z, TerminalReportTables.Decisions reports allLAPP t fs z) := by
  constructor
  · intro ref
    exact ⟨coverage_iff.mpr ref.coverage,ref.sound,ref.frozen⟩
  · rintro ⟨cov,sound,frozen⟩
    have resolved := (SourceReportSchedules.determined_iff consistent).mpr (coverage_iff.mp cov)
    exact ⟨coverage_iff.mp cov,NamedFanAgreement.of_unique (ReachableReportAgreement.determined_iff.mp resolved).2
      (fun h => h),sound,frozen⟩

/-- On its covered input domain the partial reference and the two full
    source readers accept the same fixed oracle, implementation and budget. -/
theorem specification_iff (cov : Coverage closedInputs) (obs : ReferenceObservation)
    (o : Oracle) (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    let R := reader BinderSocketBirth.combined
    let S := reader reports
    (Represents R closedInputs o ∧ MeetsSpec (SourceTableReference.paired R) o B I phys F obs) ↔
      (Represents S closedInputs o ∧ MeetsSpec (SourceTableReference.paired S) o B I phys F obs) := by
  dsimp only
  have same : Represents (reader BinderSocketBirth.combined) closedInputs o ↔ Represents (reader reports) closedInputs o := by
    constructor <;> intro rep A t ct fs r
    · exact (rep (A := A) ct fs r).trans (SourceAllowedRuns.AgreesFrom.traces (schedules cov (A := A) ct ct) .nil)
    · exact (rep (A := A) ct fs r).trans (SourceAllowedRuns.AgreesFrom.traces (schedules cov (A := A) ct ct) .nil).symm
  constructor
  · rintro ⟨rep,ref,rest⟩
    exact ⟨same.mp rep,⟨Represents.answers (same.mp rep),ref.initialWF,ref.sound,ref.frozenComplete⟩,rest⟩
  · rintro ⟨rep,ref,rest⟩
    exact ⟨same.mpr rep,⟨Represents.answers (same.mpr rep),ref.initialWF,ref.sound,ref.frozenComplete⟩,rest⟩

end S8S10.PortOrigin.BinderPortAdmission
