import S8S10.BindingReportSupport
import S8S10.FinitePortCertificateScope
import S8S10.GroupedSelfLive
import S8S10.LampingRemainingGoals
import S8S10.OmegaCommHistories

namespace S8S10.PortOrigin.CommHistoryCompatibility

open CompleteKeyReference (Reports reader)
open CompleteKeyDecisions (Selects at_key)
open BindingReportSupport (OffDiagonal)
open ReachableSourceReference (closedInputs Determined Represents)
open SourceTableSemantics (Justifies Fires)

/-- A proof-side test on actual reports at the same complete producer key.
    It retains an existing ordered report, including its original marks. -/
def confirmed (D : Reports) : Reports := fun t g k => BindingReportSupport.confirmed (D t g k)

def Coverage (D : Reports) : Prop :=
  ∀ s : SourceDecisionView.Site (reader (confirmed D)) closedInputs, ∃ k,
    CompleteMeetingKeys.key s.term s.state s.positive s.negative = some k ∧
    (Selects D s.term s.state.initialNet k false ∨
      (Selects D s.term s.state.initialNet k true ∧ ¬ OffDiagonal (D s.term s.state.initialNet k)))

theorem determined_iff (D : Reports) : Determined (reader (confirmed D)) closedInputs ↔ Coverage D := by
  constructor
  · intro det s
    obtain ⟨k,named⟩ := CompleteKeyReference.names s
    obtain ⟨d,only⟩ := det s
    exact ⟨k,named,BindingReportSupport.coverage_iff.mp ⟨d,(at_key named).mp ((only d).mpr rfl)⟩⟩
  · intro cover s
    obtain ⟨k,named,raw⟩ := cover s
    obtain ⟨d,w⟩ := BindingReportSupport.coverage_iff.mpr raw
    refine ⟨d,fun b => ⟨?_,?_⟩⟩
    · intro atSite
      exact BindingReportSupport.unique w ((at_key named).mp atSite)
    · rintro rfl
      exact (at_key named).mpr w

/-- A source of counterevidence to a diagonal decision has a finite witness
    searchable on its given script, including a table which selects no patch. -/
theorem off_diagonal_iff (ct : t.Closed) :
    OffDiagonal (CommRowSourceHistory.reports P t g k) ↔ ∃ xs w,
      w ∈ CommHistorySearch.tables P t g k xs ∧ ∃ i j, i ≠ j ∧ BindingChoice.binding w i j := by
  unfold OffDiagonal
  exact exists_congr fun _ => exists_congr fun _ => and_congr_left fun _ => (CommHistorySearch.mem_tables ct).symm

private def crosses (w : FanJointWitness.Cells) :=
  (w false true).any (fun ws => !ws.isEmpty) || (w true false).any (fun ws => !ws.isEmpty)

private theorem crosses_iff (w : FanJointWitness.Cells) :
    crosses w = true ↔ ∃ i j : Bool, i ≠ j ∧ BindingChoice.binding w i j := by
  simp [crosses,BindingChoice.binding,Bool.exists_bool]

/-- Check the two cross cells of every report obtainable on this script.
    This is an executable test once the source port map is supplied. -/
def noCrossAt (P : CompletePortLamping.PortMap) (t : Term) (g : Net Tag) (k : CompleteMeetingKeys.Key)
    (xs : List Source.Addr) (_s : Development.Marked) : Bool :=
  (CommHistorySearch.tables P t g k xs).all fun w => !(crosses w)

theorem no_cross_iff (ct : t.Closed) :
    (∀ {xs s}, FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some s →
      noCrossAt P t g k xs s = true) ↔ ¬ OffDiagonal (CommRowSourceHistory.reports P t g k) := by
  constructor
  · rintro all ⟨xs,w,report,i,j,ne,edge⟩
    have mem := (CommHistorySearch.mem_tables ct).mpr report
    obtain ⟨s,q,read,_⟩ := report
    have clean := List.all_eq_true.mp (all read.legal) w mem
    simp [(crosses_iff w).mpr ⟨i,j,ne,edge⟩] at clean
  · intro none xs s _
    apply List.all_eq_true.mpr
    intro w mem
    cases cross : crosses w with
    | false => rfl
    | true => exact (none ⟨xs,w,(CommHistorySearch.mem_tables ct).mp mem,(crosses_iff w).mp cross⟩).elim

/-- Exact scope of the finite *whole source tree* check for ANN. It can
    certify every confirmed ANN on a strongly normalizing source. A source
    that admits an infinite beta path needs a different absence proof. -/
theorem finite_ann_iff (ct : t.Closed) :
    (Selects (CommRowSourceHistory.reports P) t g k true ∧
      ∃ n, FinitePortCompletion.check (noCrossAt P t g k) [] (FiniteSourceHistory.initial t) n = true) ↔
      (¬ Schedule.InfiniteRun Term.Beta t) ∧ Selects (confirmed (CommRowSourceHistory.reports P)) t g k true := by
  have finite_ := FinitePortCertificateScope.finite_certificate (noCrossAt P t g k) [] (FiniteSourceHistory.initial t)
  simp only [FiniteSourceHistory.initial_erase,List.nil_append] at finite_
  rw [finite_,no_cross_iff ct]
  change _ ↔ _ ∧ BindingReportSupport.Selects (BindingReportSupport.confirmed (CommRowSourceHistory.reports P t g k)) true
  rw [BindingReportSupport.ann_iff]
  exact ⟨fun ⟨pick,norm,clean⟩ => ⟨norm,pick,clean⟩,fun ⟨norm,pick,clean⟩ => ⟨pick,norm,clean⟩⟩

/-- Reuse the reference contract with this choice of reports. Uniqueness is
    automatic. Coverage still asks for genuinely witnessed four-port tables. -/
theorem reference_iff (D : Reports) (expose : LampingPublicCriterion.TerminalGraph → V)
    (decode : V → AddressReadback.Query) :
    let R := reader (confirmed D)
    let obs := (RetainedAddressCriterion.reading decode).observe (expose ∘ LampingPublicCriterion.retained)
    (∃ o, Represents R closedInputs o ∧ ReferenceAdequate (SourceTableReference.paired R) o obs) ↔
      Coverage D ∧ RetainedAddressCriterion.Certifies (confirmed D) expose decode ∧
        LampingRemainingGoals.RemainingExpansion R := by
  dsimp only
  apply (LampingRemainingGoals.reference_iff (confirmed D) expose decode).trans
  rw [← LampingReportAgreement.determined_iff,determined_iff]

section Mixed
open GroupedSelfLive (src meeting script)
open OmegaCommHistories (base reports)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

def mixedKey := (CompleteMeetingKeys.key src meeting 20 25).get (by decide +kernel)

theorem mixed_key : CompleteMeetingKeys.key src meeting 20 25 = some mixedKey := (Option.some_get _).symm

private def profile (w : FanJointWitness.Cells) :=
  ([false,true].flatMap fun i => [false,true].map fun j => (w i j).map List.length, BindingChoice.select w)

/-- Both ordinary scripts enter the same six-step native contact. Every
    cell is observed; a zero counts an observed empty list. -/
theorem mixed_tables (diagonal : Bool) :
    (CommHistorySearch.tables base src GroupedSelfLive.start.net mixedKey (script diagonal)).map profile =
      [(if diagonal then [some 1,some 0,some 0,some 1] else [some 1,some 1,some 1,some 1],some diagonal)] := by
  cases diagonal <;> decide +kernel

theorem mixed_report (d : Bool) : ∃ w, reports src GroupedSelfLive.start.net mixedKey (script d) w ∧ BindingChoice.select w = some d := by
  have mem : ((if d then [some 1,some 0,some 0,some 1] else [some 1,some 1,some 1,some 1]),some d) ∈
      (CommHistorySearch.tables base src GroupedSelfLive.start.net mixedKey (script d)).map profile := by rw [mixed_tables]; simp
  obtain ⟨w,found,shape⟩ := List.mem_map.mp mem
  exact ⟨w,(CommHistorySearch.mem_tables GroupedSelfLive.closed).mp found,congrArg Prod.snd shape⟩

private theorem mixed_initial : meeting.initialNet = GroupedSelfLive.start.net :=
  RefState.initialNet_of_steps (GroupedSelfLive.reached (fun _ _ _ => false))

theorem mixed_raw (d : Bool) : Justifies (reader reports) src meeting 20 25 d := by
  rw [at_key mixed_key,mixed_initial]
  exact ⟨script d,mixed_report d⟩

theorem no_raw_contract (obs : ReferenceObservation) : ¬ CompleteKeySpecification.Contract reports obs := by
  intro contract
  let site : SourceDecisionView.Site (reader reports) closedInputs :=
    ⟨GroupedSelfLive.place,src,GroupedSelfLive.closed,meeting.past.reverse,meeting,20,25,
      GroupedSelfLive.legal _,GroupedSelfLive.live⟩
  obtain ⟨_,only⟩ := contract.choices site
  exact Bool.noConfusion (((only false).mp (mixed_raw false)).symm.trans ((only true).mp (mixed_raw true)))

theorem mixed_confirmed (d : Bool) : Justifies (reader (confirmed reports)) src meeting 20 25 d ↔ d = false := by
  rw [at_key mixed_key,mixed_initial]
  have comm := (BindingReportSupport.comm_iff (R := reports src GroupedSelfLive.start.net mixedKey)).mpr
    (show Selects reports src GroupedSelfLive.start.net mixedKey false from ⟨script false,mixed_report false⟩)
  exact ⟨fun h => BindingReportSupport.unique h comm,fun e => e ▸ comm⟩

end Mixed

section Omega
open ReferenceExamples (omega)
open OmegaAuditedOrigins (Shape g seed)
open OmegaCommHistories (reports)
open ProducerOmegaPeriod (completeName)

private theorem omega_at_key (id : completeName shape = some nm) (d : Bool) :
    Selects (confirmed reports) omega g nm d ↔ Selects reports omega g nm d := by
  refine ⟨BindingReportSupport.forget,?_⟩
  rintro ⟨xs,w,raw,chosen⟩
  cases shape with
  | crossing k =>
    obtain ⟨_,_,rfl⟩ := (OmegaCommHistories.crossing_selected id).mp ⟨raw,chosen⟩
    exact BindingReportSupport.comm_iff.mpr ⟨xs,w,raw,chosen⟩
  | operand k col =>
    refine ⟨xs,w,⟨raw,?_⟩,chosen⟩
    intro ys z other i j entry
    have eq := ((OmegaCommHistories.operands id id).mp other).2.trans
      ((OmegaCommHistories.operands id id).mp raw).2.symm
    simpa only [eq] using entry

theorem omega_waiting (pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) l seed r)
    (live : HistoryOracle.LiveFan r p n) (d : Bool) :
    Justifies (reader (confirmed reports)) omega r p n d ↔ d = FrontCopyFanHistory.compareRequests r p n := by
  obtain ⟨shape,raw⟩ := ProducerOmegaCofinal.classify pre live
  obtain ⟨nm,named,shapeId,_⟩ := ProducerOmegaPeriod.actual_name pre live raw
  have input : r.initialNet = g := RefState.initialNet_of_steps pre
  have before := OmegaCommHistories.waiting pre live d
  rw [at_key named,input] at before ⊢
  exact (omega_at_key shapeId d).trans before

theorem omega_agreement : SourceAllowedRuns.AgreesFrom seed (Fires (reader (confirmed reports)) omega)
    (RefFire FrontCopyFanHistory.compareRequests) := by
  intro l r pre f s
  constructor
  · rintro ⟨⟨_,fired⟩,just⟩
    exact SourcePrefixReplay.switch_step fired fun d answer =>
      ((omega_waiting pre (SourcePrefixReplay.fan_active fired answer) d).mp (just d answer)).symm
  · intro fired
    exact SourceTableSemantics.of_justified fired fun d answer =>
      (omega_waiting pre (SourcePrefixReplay.fan_active fired answer) d).mpr (SourceTableReference.recorded fired answer).symm

theorem omega_schedules : Schedule.Trace (Fires (reader (confirmed reports)) omega) fs seed r ↔
    Schedule.Trace (RefFire FrontCopyFanHistory.compareRequests) fs seed r := omega_agreement.traces .nil

theorem omega_maximal : (Schedule.InfiniteRun (Schedule.Unlabelled (Fires (reader (confirmed reports)) omega)) seed) ∧
    ∀ {out}, Schedule.MaximalRun (Schedule.Unlabelled (Fires (reader (confirmed reports)) omega)) seed out → out = none := by
  constructor
  · have h := omega_agreement.maximal.mpr (Schedule.MaximalRun.infinite FrontCopyOmegaLoop.reference_all_diverge.1)
    cases h with | infinite path => exact path
  · exact fun run => FrontCopyOmegaLoop.reference_all_diverge.2 (omega_agreement.maximal.mp run)

end Omega
end S8S10.PortOrigin.CommHistoryCompatibility
