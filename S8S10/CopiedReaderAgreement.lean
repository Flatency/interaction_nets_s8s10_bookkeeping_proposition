import S8S10.CopiedInitialCutAgreement
import S8S10.CopiedNativeBinding

namespace S8S10.PortOrigin.CopiedReaderAgreement

open SourceReportSchedules (Selects reader completion)
open CopiedReturnReference (oldChoice base reports)
open CopiedReturnDecisions (Witness Requirement)

/-- Across the old readers, with a full copied-producer observation present,
    a contrary COMM can only come from the direct native-socket reader. This
    applies even when the new observation itself selects no patch. -/
theorem old_comm_iff (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (read : CopiedProducerReports.reports t g k xs w) :
    Selects base t g k false ↔ Selects NativeBinderSocketRead.computed t g k false := by
  obtain ⟨group,birth⟩ := CopiedNativeGeometry.excludes read
  have ret : ¬ Selects BinderReturnReference.returns t g k false := by
    intro h
    obtain ⟨f,found,_,pick⟩ := (ReturnPortAgreement.selects_iff ct input).mp h
    exact ReturnForkPartition.no_comm input found pick
  have grp : ¬ Selects BinderSubtreeReference.graphRows t g k false := by
    rintro ⟨_,_,⟨_,_,_,found,_⟩,_⟩
    simp [group] at found
  have bor : ¬ Selects BinderSocketBirth.computed t g k false := by
    rintro ⟨_,_,⟨_,_,_,_,_,found,_⟩,_⟩
    simp [birth] at found
  have cut : ¬ Selects InputGraphSocketBindings.computed t g k false := by
    intro h
    exact CopiedInitialCutAgreement.no_copied_report ((InitialCutDecision.selects_iff ct).mp h) read
  change Selects (DescendantWindowSpec.add _ BinderReturnReference.returns) _ _ _ _ ↔ _
  simp only [SharedInputGraphSpec.selects_add,ret,or_false,BinderSubtreeReference.reports,
    BinderSubtreeReference.base,BinderSocketBirth.combined,grp,cut,bor]

theorem old_at_witness (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (hit : Witness t g k) :
    oldChoice t g k false ↔ Selects NativeBinderSocketRead.computed t g k false := by
  obtain ⟨_,_,read,_,_⟩ := hit
  exact (CopiedReturnReference.old_iff ct input).symm.trans (old_comm_iff ct input read)

/-- What remains to check if a copied observation selects ANN. It already
    supplies coverage. Agreement is exactly absence of the direct COMM. -/
theorem requirement_at_witness (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (hit : Witness t g k) :
    Requirement t g k ↔ ¬ Selects NativeBinderSocketRead.computed t g k false := by
  simp [Requirement,hit,old_at_witness ct input hit]

/-- On a valid closed input no copied report can coexist with an old COMM,
    even if the reports were obtained on different source scripts. -/
theorem no_old_comm (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (copied : CopiedProducerReports.reports t g k xs w) : ¬ Selects base t g k false :=
  fun old => CopiedNativeBinding.no_native_comm copied ((old_comm_iff ct input copied).mp old)

theorem no_cross (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (hit : Witness t g k) : ¬ oldChoice t g k false := by
  obtain ⟨_,_,rd,_,_⟩ := hit
  exact fun old => no_old_comm ct input rd ((CopiedReturnReference.old_iff ct input).mpr old)

/-- Coverage is supplied by either reader. All remaining contradictions
    would already be contradictions among the old reports at this key. -/
def At (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) : Prop :=
  ((∃ d, oldChoice t g k d) ∨ Witness t g k) ∧ ¬ (oldChoice t g k false ∧ oldChoice t g k true)

theorem at_iff (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t) :
    Requirement t g k ↔ At t g k := by
  simp only [Requirement,At]
  have := no_cross (k := k) ct input
  grind

/-- At every key where the old readers could decide at least once, adding
    copied reports preserves the entire set of permitted answers. -/
theorem preserved (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (covered : ∃ d, Selects base t g k d) : Selects reports t g k b ↔ Selects base t g k b := by
  rw [SharedInputGraphSpec.selects_add,CopiedReturnDecisions.new_iff]
  refine or_iff_left_of_imp ?_
  rintro ⟨rfl,hit⟩
  obtain ⟨d,pick⟩ := covered
  cases d with
  | true => exact pick
  | false => exact (no_cross ct input hit ((CopiedReturnReference.old_iff ct input).mp pick)).elim

theorem at_copied (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (hit : Witness t g k) : Selects reports t g k d ↔ d = true := by
  rw [CopiedReturnDecisions.choices ct input]
  cases d <;> simp [hit,no_cross ct input hit]

/-- The two native prefixes may use different oracles, node numbers and
    orders. Producer ancestry identifies the contact before asking what it
    means. Lexical evidence from either prefix settles the other one. -/
theorem across_prefixes (ct : t.Closed)
    (left : Schedule.Steps (RefStep o) l (refInit A t) r)
    (right : Schedule.Steps (RefStep o') m (refInit A t) z)
    (same : ProducerBindingTransport.Same r p n z q a)
    (source : SourceTableSemantics.Justifies (reader CopiedProducerReports.reports) t r p n answer) :
    answer = true ∧ ∀ d, SourceTableSemantics.Justifies (reader reports) t z q a d ↔ d = true := by
  obtain ⟨k,first,second⟩ := same
  rw [SharedInputGraphSpec.named _ first,RefState.initialNet_of_steps left] at source
  obtain ⟨ann,hit⟩ := CopiedReturnDecisions.new_iff.mp source
  refine ⟨ann,fun d => ?_⟩
  rw [SharedInputGraphSpec.named _ second,RefState.initialNet_of_steps right]
  exact at_copied ct (Readback.graphInput_compile A ct) hit

/-- No reachability transfer from the old relation is assumed. Sites include
    any newly reachable contact of the enlarged reference. -/
def Sites : Prop := ∀ s : SourceDecisionView.Site (reader reports) ReachableSourceReference.closedInputs,
  ∃ k, ProducerBindingTransport.key s.state s.positive s.negative = some k ∧ At s.term s.state.initialNet k

theorem sites_iff : CopiedReturnDecisions.Sites ↔ Sites := by
  have local_ (s : SourceDecisionView.Site (reader reports) ReachableSourceReference.closedInputs)
      (k : ProducerBindingTransport.Key) :=
    at_iff (k := k) s.allowed (ReachableSourceReference.source_on_trace (r := refInit s.placement s.term)
      (Readback.graphInput_compile s.placement s.allowed) s.path)
  constructor <;> intro h s <;> obtain ⟨k,id,ok⟩ := h s
  · exact ⟨k,id,(local_ s k).mp ok⟩
  · exact ⟨k,id,(local_ s k).mpr ok⟩

end S8S10.PortOrigin.CopiedReaderAgreement
