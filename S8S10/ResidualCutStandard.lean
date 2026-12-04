import S8S10.ResidualCutReference
import S8S10.CopiedReaderAgreement
import S8S10.OldReaderConflicts
import S8S10.DirectHistoryAgreement

namespace S8S10.PortOrigin.ResidualCutStandard

open ResidualCutReference (reports)
open SourceReportSchedules (Selects reader completion)
open SourceDecisionView (Covered Site)
open ReachableSourceReference (Represents closedInputs)
open ProducerBindingTransport (key Key)
open OldReaderConflicts (Conflict)

theorem conflict_iff (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t) :
    Conflict reports t g k ↔ Conflict NativeBinderSocketRead.computed t g k ∨
      Conflict BinderSubtreeReference.sourceRows t g k := by
  rw [Conflict,ResidualCutReference.conflict_iff ct input,CopiedReturnDecisions.comm_iff]
  exact Iff.trans (and_congr_right (fun has => CopiedReaderAgreement.preserved ct input ⟨false,has⟩))
    (OldReaderConflicts.conflict_iff ct input)

/-- A decoded direct socket with a determined off-diagonal cell settles
    agreement of the entire union at that key. This does not imply coverage. -/
theorem direct_agreement (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (dec : NativeBinderSocketRead.decode t g k = some a)
    (certain : DirectHistoryAgreement.may t a i (!i) = false ∨ DirectHistoryAgreement.must t a i (!i) = true) :
    ¬ Conflict reports t g k := by
  intro bad
  obtain (⟨l,r⟩ | ⟨⟨_,_,⟨_,_,_,group,_⟩,_⟩,_⟩) := (conflict_iff ct input).mp bad
  · exact Bool.noConfusion (DirectHistoryAgreement.unique_choice dec certain l r)
  · simp [BinderSubtreeReference.disjoint group] at dec

/-- All evidence is derived from finite source histories. The only two
    consistency tests left are *within* readers, on the same native key.
    This includes sites first reached through a formerly missing contact. -/
structure LocalCheck (t : Term) (g : Net Tag) (k : Key) : Prop where
  covered : (∃ d, CopiedReturnReference.oldChoice t g k d) ∨
    CopiedReturnDecisions.Witness t g k ∨ ResidualCutReference.Witness t g k
  direct : ¬ Conflict NativeBinderSocketRead.computed t g k
  grouped : ¬ Conflict BinderSubtreeReference.sourceRows t g k

theorem local_iff (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t) :
    LocalCheck t g k ↔ (∃ d, Selects reports t g k d) ∧ ¬ Conflict reports t g k := by
  have cov : (∃ d, Selects reports t g k d) ↔ (∃ d, CopiedReturnReference.oldChoice t g k d) ∨
      CopiedReturnDecisions.Witness t g k ∨ ResidualCutReference.Witness t g k := by
    simp only [reports,SharedInputGraphSpec.selects_add,ResidualCutReference.base,
      CopiedReturnDecisions.choices ct input,ResidualCutReference.new_iff,Bool.exists_bool]
    grind
  rw [conflict_iff ct input,cov]
  exact ⟨fun h => ⟨h.covered,fun z => z.elim h.direct h.grouped⟩,
    fun ⟨h,no⟩ => ⟨h,fun l => no (.inl l),fun r => no (.inr r)⟩⟩

def Sites := ∀ s : Site (reader reports) closedInputs, ∃ k,
  key s.state s.positive s.negative = some k ∧ LocalCheck s.term s.state.initialNet k

theorem sites_iff : Sites ↔ Covered (reader reports) closedInputs ∧ NamedFanAgreement.Reconciles reports closedInputs := by
  rw [NamedFanAgreement.iff_unique (fun ct => ct)]
  have eq (s : Site (reader reports) closedInputs) (k : Key) := local_iff (k := k) s.allowed
    (ReachableSourceReference.source_on_trace (r := refInit s.placement s.term) (Readback.graphInput_compile s.placement s.allowed) s.path)
  constructor
  · intro all_
    refine ⟨fun s => ?_,fun s a b left right => ?_⟩
    · obtain ⟨k,named,ok⟩ := all_ s
      obtain ⟨d,found⟩ := ((eq s k).mp ok).1
      exact ⟨d,(SharedInputGraphSpec.named _ named).mpr found⟩
    · obtain ⟨k,named,ok⟩ := all_ s
      have l := (SharedInputGraphSpec.named _ named).mp left
      have r := (SharedInputGraphSpec.named _ named).mp right
      cases a <;> cases b <;> first | rfl | exact (((eq s k).mp ok).2 ⟨l,r⟩).elim | exact (((eq s k).mp ok).2 ⟨r,l⟩).elim
  · rintro ⟨has,con⟩ s
    obtain ⟨d,found⟩ := has s
    obtain ⟨_,_,⟨k,named,_⟩,_⟩ := (show SourceTableSemantics.Justifies _ _ _ _ _ _ from found)
    refine ⟨k,named,(eq s k).mpr ⟨⟨d,(SharedInputGraphSpec.named _ named).mp found⟩,?_⟩⟩
    rintro ⟨c,a⟩
    exact Bool.noConfusion (con s ((SharedInputGraphSpec.named _ named).mpr c) ((SharedInputGraphSpec.named _ named).mpr a))

/-- Specification of this particular reference, without an implementation. -/
structure Standard (obs : ReferenceObservation) : Prop where
  sites : Sites
  sound : ∀ {A t fs z} (ct : t.Closed), TerminalReportTables.Decisions reports A t fs z →
    ∃ (h : Lamping.Lambda.HasNF (LampingProjection.encode t)) (v : Term),
      obs.denotes z v ∧ NeededResultSpec.result ct h = LampingProjection.encode v
  frozen : ∀ {t : Term}, t.Closed → Lamping.Lambda.HasNF (LampingProjection.encode t) →
    ∃ fs z, TerminalReportTables.Decisions reports allLAPP t fs z

theorem standard_iff : Standard obs ↔ NeededResultSpec.Reference reports obs :=
  ⟨fun h => ⟨(sites_iff.mp h.sites).1,(sites_iff.mp h.sites).2,h.sound,h.frozen⟩,
    fun h => ⟨sites_iff.mpr ⟨h.coverage,h.agreement⟩,h.sound,h.frozen⟩⟩

/-- Reusable for any future source interpretation. The witnesses are
    reference oracles; no BK data structure or cost function is quantified. -/
theorem exact_reference_iff (D : SourceReportSchedules.Reports) (obs : ReferenceObservation) :
    (∃ o, Represents (reader D) closedInputs o ∧ ReferenceAdequate (SourceTableReference.paired (reader D)) o obs) ↔
      NeededResultSpec.Reference D obs := by
  rw [← NeededResultSpec.reference_iff,← CertifiedBookkeepingSpec.reference_iff,← ReportReferenceCriteria.reference_iff]
  constructor
  · rintro ⟨o,rep,ok⟩
    obtain ⟨cov,agreement⟩ := ReportReferenceCriteria.exists_policy_iff.mp ⟨o,rep⟩
    have canon : Represents (reader D) closedInputs (completion D) := ReportReferenceCriteria.exact_policy cov agreement
    exact ⟨canon,(canon.observer_iff obs).mpr ((rep.observer_iff obs).mp ok)⟩
  · exact fun h => ⟨_,h⟩

theorem reference_iff (obs : ReferenceObservation) :
    (∃ o, Represents (reader reports) closedInputs o ∧
      ReferenceAdequate (SourceTableReference.paired (reader reports)) o obs) ↔ Standard obs :=
  (exact_reference_iff reports obs).trans standard_iff.symm

theorem implementation_iff (obs : ReferenceObservation) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, Represents (reader reports) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader reports)) o B I phys F obs) ↔
      Standard obs ∧ PhysicalAddressReadback.Structural (completion reports) B I ∧
        CertifiedBookkeepingSpec.Measured reports B phys F := by
  rw [NeededResultSpec.specification_iff,standard_iff]

end S8S10.PortOrigin.ResidualCutStandard
