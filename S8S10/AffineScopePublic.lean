import S8S10.AffineScopePhysical
import S8S10.OriginalD0HaltResidual
import S8S10.CompleteKeySpecification
import S8S10.NativeCheckpointCoverage
import S8S10.NativeCommD0Ann

/-! Confirm the actual cross-birth ANN on the unchanged D₀ report union.
Local reports do not choose; a reordered source script supplies a sparse table. -/

namespace S8S10.PortOrigin.AffineScopePublic
open AffineScopePhysical
open GroupedRequestOrigins (Request)
open Source (Addr)
open Schedule (Trace)
open SourceTableSemantics (Fires)
open OriginalD0CheckedProgress (reader)
open FiniteSourceHistory (initial step run)

def name := (ProducerBindingTransport.key s4 14 19).get (by decide +kernel)
theorem named : ProducerBindingTransport.key s4 14 19 = some name :=
  (Option.some_get _).symm

private def firstUse : Addr := [.body,.fn,.body,.fn,.arg]
private def secondUse : Addr := [.body,.fn,.body,.arg]
private def moving : Request := ⟨.source [.body,.fn],secondUse,⟨[firstUse],[secondUse]⟩⟩
private def tickets :=
  (GroupedLambdaSockets.fromKey s0.net name).get (by decide +kernel)
private theorem decoded : GroupedLambdaSockets.fromKey s0.net name = some tickets :=
  (Option.some_get _).symm

private theorem pos_origin :
    FrozenSocketOrigins.locate s0.net name.1 = some (.front (.node .lam (.source [.body,.arg])) 0 moving) := rfl
private theorem neg_origin :
    FrozenSocketOrigins.locate s0.net name.2 = some (.front (.node .lam (.source [.body,.arg,.body,.fn,.body])) 1 moving) := rfl

private theorem lexical : ∀ side use, use ∈ moving.uses.get side → Source.binderAt source use = some [.body,.fn] := by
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

private def inner : Addr := [.body,.arg,.body]
private def outer_ : Addr := [.body]
private def script := [inner,outer_]
private def sourceAfter := (run (initial source) script).get (by decide +kernel)
private def rows := SparseGroupedSource.observe source sourceAfter tickets

/-- The syntactic inner contraction is taken before the source copy.
The physical inner contraction occurs after copying the outer lambda. -/
theorem sparse_diagonal :
    SparseBindingEvidence.allRows source s0.net name script rows ∧
      BindingChoice.select rows = some true := by
  refine ⟨.inl ⟨tickets,sourceAfter,decoded,(Option.some_get _).symm,rfl,?_⟩,?_⟩
  · intro i j
    cases i <;> cases j <;> decide +kernel
  · decide +kernel

private def inputExposure := (InputGraphSocketBindings.exposure source s0.net name).get (by decide +kernel)
private theorem actual_input : InputGraphSocketBindings.exposure source s0.net name = some inputExposure :=
  (Option.some_get _).symm

private def inputTable := InputGraphSocketBindings.fromInput source (Source.binderAt source) inputExposure
private theorem input_rows (ct : source.Closed) :
    InputGraphSocketBindings.fromInput source (InputGraphBindingLookup.input source ct) inputExposure = inputTable := by
  rw [show InputGraphBindingLookup.input source ct = Source.binderAt source from funext (InputGraphBindingLookup.input_eq ct)]
  rfl

theorem input_no_cross : ¬ PositiveReportSupport.OffDiagonal InputGraphSocketBindings.computed source s0.net name := by
  rintro ⟨ps,table,⟨ct,e,found,path,value⟩,i,j,off,occupied⟩
  cases Option.some.inj (actual_input.symm.trans found)
  rw [value.trans (input_rows ct)] at occupied
  cases i <;> cases j
  · exact off rfl
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding inputTable false true) occupied
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding inputTable true false) occupied
  · exact off rfl

private def window := (LampingBinderCut.window s0.net name).get (by decide +kernel)
private theorem actual_window : LampingBinderCut.window s0.net name = some window :=
  (Option.some_get _).symm
private abbrev origins := LocalCutHistory.origins window
private abbrev start := initial source
private def inState := (step start inner).get (by decide +kernel)
private def outState := (step start outer_).get (by decide +kernel)
private def bothState := (step inState outer_).get (by decide +kernel)
private theorem redexes : FiniteSourceHistory.redexAddresses start = [outer_,inner] := by decide +kernel
private theorem inner_redexes : FiniteSourceHistory.redexAddresses inState = [outer_] := by decide +kernel

private theorem first_step_cases (hit : step start a = some s) :
    (a = outer_ ∧ s = outState) ∨ (a = inner ∧ s = inState) := by
  have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨s,hit⟩
  rw [redexes] at mem
  rcases (show a = outer_ ∨ a = inner from by simpa using mem) with rfl|rfl
  · exact .inl ⟨rfl,Option.some.inj (hit.symm.trans (Option.some_get _).symm)⟩
  · exact .inr ⟨rfl,Option.some.inj (hit.symm.trans (Option.some_get _).symm)⟩

private theorem clear_of_check {s : Development.Marked} {ps : List Addr}
    (h : LocalCutHistory.check origins s ps = true) : LocalCutHistory.clear s origins = true := by
  cases ps with
  | nil => exact h
  | cons a as => exact (Bool.and_eq_true_iff.mp h).1

private theorem legal_local_prefix (h : LocalCutHistory.check origins start ps = true) :
    ps = [] ∨ ps = [inner] := by
  cases ps with
  | nil => exact .inl rfl
  | cons a as =>
    obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨s,hit,rest⟩ := (Option.any_eq_true ..).mp h
    rcases first_step_cases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have bad : LocalCutHistory.clear outState origins = false := by decide +kernel
      have impossible := clear_of_check rest
      rw [bad] at impossible
      contradiction
    · cases as with
      | nil => exact .inr rfl
      | cons b bs =>
        obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp rest
        obtain ⟨v,fired,clean⟩ := (Option.any_eq_true ..).mp h
        have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨v,fired⟩
        rw [inner_redexes,List.mem_singleton] at mem
        subst b
        have next_ : step inState outer_ = some bothState := (Option.some_get _).symm
        cases Option.some.inj (fired.symm.trans next_)
        have bad : LocalCutHistory.clear bothState origins = false := by decide +kernel
        have impossible := clear_of_check clean
        rw [bad] at impossible
        contradiction

private def initialCut := (ResidualInitialCut.read s0.net name start).get (by decide +kernel)
private def localTable := LampingSourceTableReader.markings initialCut.next initialCut.rows

private theorem local_reports_table (reported : LocalCutHistory.reports source s0.net name ps table) :
    table = localTable := by
  obtain ⟨w,pre,s,e,win,checked,ran,hit,_,cols⟩ := reported
  cases Option.some.inj (actual_window.symm.trans win)
  rcases legal_local_prefix checked with rfl|rfl
  · cases ran
    have found : ResidualInitialCut.read s0.net name start = some initialCut := (Option.some_get _).symm
    cases Option.some.inj (found.symm.trans hit)
    exact cols
  · have known : run start [inner] = some inState := by decide +kernel
    cases Option.some.inj (known.symm.trans ran)
    have missing : ResidualInitialCut.read s0.net name inState = none := rfl
    rw [missing] at hit
    cases hit

/-- All successful local reports agree, but their table cannot select a
patch. The sparse grouped source observation is essential to this proof. -/
theorem local_no_choice (reported : LocalCutHistory.reports source s0.net name ps table) :
    BindingChoice.select table = none := by
  rw [local_reports_table reported]
  decide +kernel

theorem local_no_cross : ¬ PositiveReportSupport.OffDiagonal LocalCutHistory.reports source s0.net name := by
  rintro ⟨ps,table,reported,i,j,off,occupied⟩
  rw [local_reports_table reported] at occupied
  cases i <;> cases j
  · exact off rfl
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding localTable false true) occupied
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding localTable true false) occupied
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
  · exact local_no_cross ⟨ps,table,local_,i,j,off,occupied⟩
  · obtain ⟨_,_,found,_⟩ := later
    rw [no_residual] at found; cases found
  · obtain ⟨_,_,_,_,_,found,_⟩ := body
    rw [no_eager] at found; cases found
  · exact sparse_no_cross ⟨ps,table,sp,i,j,off,occupied⟩
  · exact history_no_cross ⟨ps,table,extra,i,j,off,occupied⟩

theorem confirmed : GeneralPortReference.meaning source s0.net name script rows := by
  refine ⟨.inl (.inr sparse_diagonal.1),?_⟩
  intro ps other reported i j occupied
  by_cases eq : i = j
  · subst j
    cases i <;> unfold BindingChoice.binding <;> decide +kernel
  · exact (no_raw_cross ⟨ps,other,reported,i,j,eq,occupied⟩).elim

theorem justified : SourceTableSemantics.Justifies reader source s4 14 19 true := by
  have initial_ : s4.initialNet = s0.net := by decide +kernel
  have complete : CompleteMeetingKeys.key source s4 14 19 =
      some ((CompleteMeetingKeys.key source s4 14 19).get (by decide +kernel)) :=
    (Option.some_get _).symm
  exact ⟨script,rows,(CompleteKeyReference.report_iff complete).mpr
    ⟨name,named,initial_.symm ▸ confirmed⟩,sparse_diagonal.2⟩

theorem public_ann : Fires reader source s4 f5 s5 := by
  apply SourceTableSemantics.of_justified fire5
  intro b h
  change some true = some b at h
  cases h
  exact justified

private theorem nonfan (edge : RefFire o r f s) (off : f.action.pairing = none) :
    Fires reader source r f s :=
  SourceTableSemantics.of_justified edge (by intro b paired; rw [off] at paired; cases paired)

theorem trace : Trace (Fires reader source) frames s0 s18 := by
  exact .cons (nonfan fire1 rfl) (
    .cons (nonfan fire2 rfl) (
    .cons (nonfan fire3 rfl) (
    .cons (nonfan fire4 rfl) (
    .cons public_ann (
    .cons (nonfan fire6 rfl) (
    .cons (nonfan fire7 rfl) (
    .cons (nonfan fire8 rfl) (
    .cons (nonfan fire9 rfl) (
    .cons (nonfan fire10 rfl) (
    .cons (nonfan fire11 rfl) (
    .cons (nonfan fire12 rfl) (
    .cons (nonfan fire13 rfl) (
    .cons (nonfan fire14 rfl) (
    .cons (nonfan fire15 rfl) (
    .cons (nonfan fire16 rfl) (
    .cons (nonfan fire17 rfl) (
    .cons (nonfan fire18 rfl) (.nil))))))))))))))))))

theorem uncovered : NativeCheckpointCoverage.covered frames = false := by decide +kernel

theorem ordinary_clause : source.Closed ∧
    CompleteKeySpecification.Halt OriginalD0CheckedProgress.reports placement source frames s18 ∧
    frames.length = 18 ∧ NativeCheckpointCoverage.covered frames = false ∧ ReadsRoot s18.net value ∧
    ∀ v, ReadsRoot s18.net v → Quot.mk Term.Beta source = Quot.mk Term.Beta v :=
  ⟨closed,⟨trace,no_active⟩,rfl,uncovered,output,fun _ => ordinary_sound⟩

/-- Equal length and bare endpoint, not equality of retained histories. -/
theorem all_schedules
    (walk : Schedule.MaximalRun (Schedule.Unlabelled (Fires reader source)) s0 out) :
    ∃ u, out = some (18,u) ∧ graphOf u.net = graphOf s18.net := by
  have wf := reference_compiled_wellFormed (A := placement) (o := oracle) closed
    (Schedule.Steps.nil (s := s0))
  exact CompleteKeyTerminalSchedules.all_schedules
    (OriginalD0CheckedProgress.coherent source) wf trace no_active walk

end S8S10.PortOrigin.AffineScopePublic
