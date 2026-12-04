import S8S10.InitialCutDecision
import S8S10.CopiedProducerReports
import S8S10.ReturnCoverageAudit

namespace S8S10.PortOrigin.CopiedReturnReference

open SourceReportSchedules (Reports Selects reader completion)
open ProducerBindingTransport (key Key)
open SourceDecisionView (Site Covered)
open ReachableSourceReference (Represents closedInputs)
open SourceTableSemantics (Fires Justifies)
open BinderPortExposure (predict)
open BindingChoice (select)

abbrev base := BinderReturnReference.reports
abbrev extend (more : Reports) := DescendantWindowSpec.add base more
abbrev reports := extend CopiedProducerReports.reports

/-- Scriptwise and tablewise identity with the existing history reader,
    on the actual waiting pair, before selecting either native patch. -/
theorem native_reports : reader reports t r p n xs w ↔
    reader base t r p n xs w ∨ DynamicCopySockets.reader t r p n xs w := by
  rw [← CopiedProducerReports.reader_iff]
  constructor
  · rintro ⟨k,id,old | copied⟩
    · exact .inl ⟨k,id,old⟩
    · exact .inr ⟨k,id,copied⟩
  · rintro (⟨k,id,old⟩ | ⟨k,id,copied⟩)
    · exact ⟨k,id,.inl old⟩
    · exact ⟨k,id,.inr copied⟩

/-- Reports on copied application producers may overlap the older readers.
    All successful reports count, and conflicting evidence still invalidates
    the reference. Scope is given by the source and native producers only. -/
def oldChoice (t : Term) (g : Net Tag) (k : Key) (d : Bool) : Prop :=
  match MultiOwnerBodyReturn.fromKey t g k with
  | some f => d = true ∧ ReturnPortAgreement.Exposed t f ∧
      ∀ b, AffineReturnPorts.sites f.row b = AffineReturnPorts.sites f.col b
  | none =>
    let native := match predict t g k with
      | some w => (∃ xs, BinderPortExposure.Exposed t g k xs) ∧ select w = some d
      | none => if BinderSocketSeparation.useBirth t g k then d = false ∧ BinderBirthRectangle.Full t g k
          else Selects NativeBinderSocketRead.computed t g k d
    (native ∨ InitialCutDecision.query t g k = some d) ∨ Selects BinderSubtreeReference.sourceRows t g k d

theorem old_iff (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t) :
    Selects base t g k d ↔ oldChoice t g k d := by
  cases found : MultiOwnerBodyReturn.fromKey t g k with
  | some f =>
    simpa only [oldChoice,found,← ReturnForkIdentity.ann_iff_equal_sites input found,ReturnCoverageSpec.ann_iff]
      using ReturnCoverageSpec.decision_iff (d := d) ct input found
  | none =>
    rw [ReturnPortAgreement.choices ct input]
    simp [ReturnPortAgreement.Allows,oldChoice,found,BinderSubtreeReference.allows,BinderSubtreeReference.baseAllows,
      InitialCutDecision.exact_query ct]
    rfl

def Choice (more : Reports) (t : Term) (g : Net Tag) (k : Key) (d : Bool) : Prop :=
  oldChoice t g k d ∨ Selects more t g k d

theorem choices (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t) :
    Selects (extend more) t g k d ↔ Choice more t g k d := by
  rw [SharedInputGraphSpec.selects_add,old_iff ct input,Choice]

theorem site_iff (s : Site (reader (extend more)) closedInputs)
    (named : key s.state s.positive s.negative = some k) :
    s.allows d ↔ Choice more s.term s.state.initialNet k d := by
  have input := ReachableSourceReference.source_on_trace (r := refInit s.placement s.term)
    (Readback.graphInput_compile s.placement s.allowed) s.path
  exact (SharedInputGraphSpec.named _ named).trans (choices s.allowed input)

def Sites (more : Reports) : Prop := ∀ s : Site (reader (extend more)) closedInputs, ∃ k,
  key s.state s.positive s.negative = some k ∧ ∃ d, ∀ b, Choice more s.term s.state.initialNet k b ↔ b = d

theorem sites_iff : Sites more ↔ Covered (reader (extend more)) closedInputs ∧
    NamedFanAgreement.Reconciles (extend more) closedInputs := by
  constructor
  · intro h
    refine ⟨fun s => ?_,NamedFanAgreement.of_unique ?_ (fun ct => ct)⟩
    · obtain ⟨_,id,d,all_⟩ := h s
      exact ⟨d,(site_iff s id).mpr ((all_ d).mpr rfl)⟩
    · intro s a b left right
      obtain ⟨_,id,d,all_⟩ := h s
      exact ((all_ a).mp ((site_iff s id).mp left)).trans ((all_ b).mp ((site_iff s id).mp right)).symm
  · rintro ⟨cov,con⟩ s
    obtain ⟨d,witness⟩ := cov s
    obtain ⟨_,_,⟨k,id,_⟩,_⟩ := (show Justifies _ _ _ _ _ _ from witness)
    exact ⟨k,id,d,fun b => ⟨fun h => NamedFanAgreement.necessary con s ((site_iff s id).mpr h) witness,
      fun eq => eq ▸ (site_iff s id).mp witness⟩⟩

/-- The same correctness and cost contract, now instantiated with the union
    of source readers. All sites reachable under that union must be checked,
    including sites newly reached after a formerly unsupported interaction. -/
theorem specification_iff (more : Reports) (obs : ReferenceObservation) (B : Implementation L M)
    (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, Represents (reader (extend more)) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader (extend more))) o B I phys F obs) ↔
    Sites more ∧ CertifiedBookkeepingSpec.Sound (extend more) obs ∧ TerminalReportTables.HasTerminalCertificates (extend more) ∧
      PhysicalAddressReadback.Structural (completion (extend more)) B I ∧ CertifiedBookkeepingSpec.Measured (extend more) B phys F := by
  rw [CertifiedBookkeepingSpec.specification_iff,sites_iff]
  exact ⟨fun ⟨ref,sim,cost⟩ => ⟨⟨ref.coverage,ref.agreement⟩,ref.sound,ref.frozen,sim,cost⟩,
    fun ⟨⟨cov,agree⟩,sound,frozen,sim,cost⟩ => ⟨⟨cov,agree,sound,frozen⟩,sim,cost⟩⟩

/-- The failure of the original coverage obligation rules out precisely
    that fixed reference instance, independently of the physical machine. -/
theorem no_old_instance (obs : ReferenceObservation) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) :
    ¬ ∃ o, Represents (reader base) closedInputs o ∧ MeetsSpec (SourceTableReference.paired (reader base)) o B I phys F obs :=
  fun spec => ReturnCoverageAudit.not_covered ((CertifiedBookkeepingSpec.specification_iff base obs B I phys F).mp spec).1.coverage

theorem keep (more : Reports) (path : Schedule.Trace (Fires (reader base) t) fs r z) :
    Schedule.Trace (Fires (reader (extend more)) t) fs r z :=
  SourceTableSemantics.mono_trace (fun ⟨k,id,w⟩ => ⟨k,id,Or.inl w⟩) path

/-- Every covering extension must add actual source evidence at the
    counterexample. This necessity does not prescribe an answer to it. -/
theorem needs_new (cover : Covered (reader (extend more)) closedInputs) :
    ∃ d, Selects more ReferenceExamples.omega OmegaEagerReaderGap.endpoint.initialNet ReturnCoverageAudit.producer d := by
  open OmegaEagerReaderGap ReferenceExamples in
  let s : Site (reader (extend more)) closedInputs :=
    ⟨_,omega,by simp [omega,dupTerm,Term.Scoped],frames,endpoint,25,28,
      keep _ ReturnCoverageAudit.prefix_,ReturnCoverageAudit.waiting.2.2.2.1⟩
  obtain ⟨d,hit⟩ := cover s
  have id : key OmegaEagerReaderGap.endpoint 25 28 = some ReturnCoverageAudit.producer := (Option.some_get _).symm
  obtain (old | extra) := (SharedInputGraphSpec.selects_add ..).mp ((SharedInputGraphSpec.named _ id).mp hit)
  · exact (ReturnCoverageAudit.waiting.2.2.2.2 d ((SharedInputGraphSpec.named _ id).mpr old)).elim
  · exact ⟨d,extra⟩

end S8S10.PortOrigin.CopiedReturnReference
