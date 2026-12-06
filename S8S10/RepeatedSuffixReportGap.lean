import S8S10.RepeatedSuffixCandidate

namespace S8S10.PortOrigin.RepeatedSuffixReportGap
open RepeatedSource (source)
open RepeatedBirthPublicComm (reader closed)
abbrev state := RepeatedSuffixCandidate.start
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
abbrev graph := state.initialNet
def key := (ProducerBindingTransport.key state 41 36).get (by decide +kernel)
theorem named : ProducerBindingTransport.key state 41 36 = some key := (Option.some_get _).symm

def exposure := (InputGraphSocketBindings.exposure source graph key).get (by decide +kernel)
theorem exposed : InputGraphSocketBindings.exposure source graph key = some exposure := (Option.some_get _).symm

def rows := InputGraphSocketBindings.fromInput source (Source.binderAt source) exposure

theorem computed_report : InputGraphSocketBindings.computed source graph key [exposure.cut] rows := by
  refine ⟨closed,exposure,exposed,rfl,?_⟩
  rw [show InputGraphBindingLookup.input source closed = Source.binderAt source from
    funext (InputGraphBindingLookup.input_eq closed)]
  rfl

theorem outer_source_cut : exposure.cut = [] := by decide +kernel

/-- The actual x-use and lexical binder in each retained f-call copy. -/
theorem cell (i j : Bool) : rows i j = if i = j then some
    [(Lineage.inserted ⟨RepeatedSource.siteF i,[]⟩ ⟨RepeatedSource.siteX true,[]⟩,
      Lineage.inserted ⟨RepeatedSource.siteF i,[]⟩ ⟨[.arg,.body,.fn],[]⟩)] else some [] := by
  cases i <;> cases j <;> decide +kernel

theorem selects_ann : BindingChoice.select rows = some true := by decide +kernel

theorem raw_ann : SourceReportSchedules.Selects GeneralPortReference.raw source graph key true := by
  refine ⟨[exposure.cut],rows,?_,selects_ann⟩
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr computed_report))))))))

theorem complete_named : ∃ full, CompleteMeetingKeys.key source state 41 36 = some full := by
  obtain ⟨fs,pre,_⟩ := RepeatedSuffixAnn.public_prefix
  obtain ⟨o,raw⟩ := FiniteNativeReplay.fixed pre
  have live : ActiveAt nativeSignature state.net 41 36 .dupPos .dupNeg := by
    unfold ActiveAt Net.HasWire
    decide +kernel
  obtain ⟨p,hp⟩ := (CompleteMeetingKeys.resident closed raw.steps).mp live.2.1
  obtain ⟨n,hn⟩ := (CompleteMeetingKeys.resident closed raw.steps).mp live.2.2.1
  exact ⟨(p,n),CompleteMeetingKeys.key_iff.mpr ⟨hp,hn⟩⟩

/-- The first remaining ANN has a real raw diagonal report. Its precise
missing obligation is universal non-crossing of the original D0 raw union,
including partial reports. A single reported diagonal does not discharge it. -/
theorem first_public_iff_no_cross :
    SourceTableSemantics.Justifies reader source state 41 36 true ↔
      ¬ PositiveReportSupport.OffDiagonal GeneralPortReference.raw source graph key := by
  obtain ⟨full,found⟩ := complete_named
  simp only [SourceTableSemantics.Justifies,reader,CompleteKeyReference.report_iff found,
    SourceReportSchedules.reader,named,Option.some.injEq,exists_eq_left']
  change SourceReportSchedules.Selects GeneralPortReference.meaning source graph key true ↔ _
  rw [PositiveReportSupport.ann_iff]
  exact and_iff_right raw_ann

theorem no_extra : PortHistoryDecoder.decode graph key = none := rfl
theorem no_grouped : GroupedLambdaSockets.fromKey graph key = none := rfl
theorem no_birth : BinderSocketBirth.decode source graph key = none := rfl
theorem native_present : (NativeBinderSocketRead.decode source graph key).isSome = true := by decide +kernel

theorem copy_pin_present : (DynamicCopySockets.pin graph key.1 false).isSome = true := by decide +kernel

theorem first_is_required (h : RepeatedSuffixCandidate.RemainingReports) :
    ¬ PositiveReportSupport.OffDiagonal GeneralPortReference.raw source graph key :=
  first_public_iff_no_cross.mp (h (state,41,36) (by change (state,41,36) ∈ (state,41,36) :: _; exact List.mem_cons_self))
end S8S10.PortOrigin.RepeatedSuffixReportGap
