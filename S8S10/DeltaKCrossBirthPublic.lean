import S8S10.DeltaKCrossBirthRaw
import S8S10.NativeCommD0Ann

namespace S8S10.PortOrigin.DeltaKCrossBirthPublic
open DeltaKPhysical (source s0 s4 closed)
open DeltaKCrossBirthRaw (name exposure rows)
open GroupedRequestOrigins (History Request)
open Source (Addr)
open Schedule (Trace)
open SourceTableSemantics (Fires)
open OriginalD0CheckedProgress (reader)

private def firstUse : Addr := [.fn,.body,.fn]
private def secondUse : Addr := [.fn,.body,.arg]
private def moving : Request := ⟨.source [.fn],secondUse,⟨[firstUse],[secondUse]⟩⟩
private def tickets :=
  (GroupedLambdaSockets.fromKey s0.net name).get (by decide +kernel)
private theorem decoded : GroupedLambdaSockets.fromKey s0.net name = some tickets :=
  (Option.some_get _).symm

private theorem pos_origin :
    FrozenSocketOrigins.locate s0.net name.1 = some (.front (.node .lam (.source [.arg])) 0 moving) := rfl
private theorem neg_origin :
    FrozenSocketOrigins.locate s0.net name.2 = some (.front (.node .lam (.source [.arg,.body])) 1 moving) := rfl

private theorem lexical : ∀ side use, use ∈ moving.uses.get side → Source.binderAt source use = some [.fn] := by
  intro side use mem
  cases side
  · have h : use = firstUse := by simpa [moving,Branches.get] using mem
    subst use
    decide +kernel
  · have h : use = secondUse := by simpa [moving,Branches.get] using mem
    subst use
    decide +kernel

private theorem separate : ∀ use ∈ moving.uses.first, use ∉ moving.uses.second := by
  intro use mem
  have h : use = firstUse := by simpa [moving] using mem
  subst use
  decide +kernel

private theorem no_cross_wire (off : i ≠ j) (wire : SparseGroupedSource.Wire) :
    ¬ SparseGroupedSource.CellWire source tickets i j wire :=
  NativeCommSourceGroups.from_key_no_wire pos_origin neg_origin decoded lexical separate off wire

theorem sparse_no_cross :
    ¬ PositiveReportSupport.OffDiagonal SparseBindingEvidence.allRows source s0.net name :=
  NativeCommSourceGroups.from_key_no_partial_cross pos_origin neg_origin decoded lexical separate

theorem grouped_no_cross : ¬ PositiveReportSupport.OffDiagonal
    (GroupedLambdaSockets.reports GroupedSocketLamping.Graph) source s0.net name := by
  rintro ⟨ps,table,reported,i,j,off,occupied⟩
  obtain ⟨k,ans,_,found,_,seen,rfl⟩ := (GroupedSocketLamping.reports_iff closed).mp reported
  cases Option.some.inj (decoded.symm.trans found)
  obtain ⟨pre,rest,s,rs,_,ran,loc,read⟩ := seen i
  obtain ⟨h,wire⟩ := (FirstForkCertificate.cell_iff loc read).mp occupied
  exact no_cross_wire off _ ⟨pre,s,ran,NativeCommD0Grouped.scoped_wire ran wire⟩

private theorem history_decoded : PortHistoryDecoder.decode s0.net name = some (.start (.body tickets)) := rfl

theorem history_no_cross : ¬ PositiveReportSupport.OffDiagonal GeneralPortReference.extra source s0.net name := by
  rintro ⟨ps,rows,⟨plan,s,dec,h,emitted⟩,i,j,off,occupied⟩
  cases Option.some.inj (dec.symm.trans history_decoded)
  cases h with
  | start w legal =>
    rcases emitted with rfl | ⟨a,b,_,rfl⟩
    · obtain ⟨ws,read,nonempty⟩ := (Option.any_eq_true ..).mp occupied
      have actual := (SparseGroupedSource.observe_some.mp read).2.2
      obtain ⟨wire,mem⟩ := List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using nonempty)
      exact no_cross_wire off wire ⟨ps,s,legal,actual ▸ mem⟩
    · obtain ⟨rfl,rfl,wire,mem⟩ := SparseBindingEvidence.single_binding.mp occupied
      exact no_cross_wire off wire ⟨ps,s,legal,mem⟩

private def inputExposure : LampingBinderCut.Exposure := ⟨DeltaKCrossBirthRaw.window,[],exposure.next⟩
private theorem actual_input : InputGraphSocketBindings.exposure source s0.net name = some inputExposure := rfl
private theorem input_rows (ct : source.Closed) :
    InputGraphSocketBindings.fromInput source (InputGraphBindingLookup.input source ct) inputExposure = rows := by
  rw [show InputGraphBindingLookup.input source ct = Source.binderAt source from funext (InputGraphBindingLookup.input_eq ct)]
  funext i j
  cases i <;> cases j <;> decide +kernel

theorem input_no_cross : ¬ PositiveReportSupport.OffDiagonal InputGraphSocketBindings.computed source s0.net name := by
  rintro ⟨ps,table,⟨ct,e,found,path,value⟩,i,j,off,occupied⟩
  cases Option.some.inj (actual_input.symm.trans found)
  rw [value.trans (input_rows ct)] at occupied
  cases i <;> cases j
  · exact off rfl
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding rows false true) occupied
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding rows true false) occupied
  · exact off rfl

private theorem no_return : MultiOwnerBodyReturn.fromKey source s0.net name = none := rfl
private theorem no_native : NativeBinderSocketRead.decode source s0.net name = none := rfl
private theorem no_birth : BinderSocketBirth.decode source s0.net name = none := rfl
private theorem no_copy (i : Bool) : DynamicCopySockets.pin s0.net name.1 i = none := by cases i <;> rfl
private theorem no_residual : GroupedResidualPins.decode s0.net name = none := rfl
private theorem no_eager : EagerBodyPins.decode s0.net name = none := rfl

private theorem no_returns : ¬ BinderReturnReference.returns source s0.net name ps table := by
  rintro ((⟨⟨f,found,_⟩,_⟩ | ⟨p,_,found,_⟩) | ⟨f,_,_,_,_,_,found,_⟩)
  · rw [no_return] at found; cases found
  · have absent : IdentityCallerWindow.decode source s0.net name = none := rfl
    rw [absent] at found; cases found
  · rw [no_return] at found; cases found

theorem no_raw_cross : ¬ PositiveReportSupport.OffDiagonal GeneralPortReference.raw source s0.net name := by
  rintro ⟨ps,table,((((((early|copied)|local_)|later)|body)|sp)|extra),i,j,off,occupied⟩
  · change BinderReturnReference.reports source s0.net name ps table at early
    rcases early with (((native_|initial_)|grouped)|ret)
    · rcases native_ with ⟨_,a,_,found,_⟩ | ⟨_,p,_,_,_,found,_⟩
      · rw [no_native] at found; cases found
      · rw [no_birth] at found; cases found
    · exact input_no_cross ⟨ps,table,initial_,i,j,off,occupied⟩
    · exact grouped_no_cross ⟨ps,table,grouped,i,j,off,occupied⟩
    · exact no_returns ret
  · exact CopiedReturnCalls.silent (j := false) (.inl (no_copy false)) copied
  · exact DeltaKCrossBirthRaw.local_no_cross ⟨ps,table,local_,i,j,off,occupied⟩
  · obtain ⟨_,_,found,_⟩ := later
    rw [no_residual] at found; cases found
  · obtain ⟨_,_,_,_,_,found,_⟩ := body
    rw [no_eager] at found; cases found
  · exact sparse_no_cross ⟨ps,table,sp,i,j,off,occupied⟩
  · exact history_no_cross ⟨ps,table,extra,i,j,off,occupied⟩

theorem confirmed : GeneralPortReference.meaning source s0.net name [[]] rows := by
  refine ⟨DeltaKCrossBirthRaw.raw_diagonal.1,?_⟩
  intro ps other reported i j occupied
  by_cases eq : i = j
  · subst j
    cases i <;> unfold BindingChoice.binding <;> decide +kernel
  · exact (no_raw_cross ⟨ps,other,reported,i,j,eq,occupied⟩).elim

open DeltaKPhysical

theorem public_ann : Fires reader source s4 f4 s5 := by
  apply SourceTableSemantics.of_justified fire4
  intro b h
  change some true = some b at h
  cases h
  have initial : s4.initialNet = s0.net := by decide +kernel
  have named : CompleteMeetingKeys.key source s4 10 15 =
      some ((CompleteMeetingKeys.key source s4 10 15).get (by decide +kernel)) :=
    (Option.some_get _).symm
  exact ⟨[[]],rows,(CompleteKeyReference.report_iff named).mpr
    ⟨name,DeltaKCrossBirthRaw.named,initial.symm ▸ confirmed⟩,DeltaKCrossBirthRaw.raw_diagonal.2⟩

end S8S10.PortOrigin.DeltaKCrossBirthPublic
