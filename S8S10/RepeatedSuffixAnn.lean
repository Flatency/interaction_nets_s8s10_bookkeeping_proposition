import S8S10.RepeatedBirthPublicRoot
import S8S10.NativeCommD0Ann

namespace S8S10.PortOrigin.RepeatedSuffixAnn
open Source (Addr)
open RepeatedSource (source)
open RepeatedBirthPublicComm (after reader closed)
open GroupedRequestOrigins (History Request)
open FiniteSourceHistory (initial run step)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
abbrev graph := after.initialNet
def owner : Addr := [.fn]
def object : Addr := [.arg,.body,.arg]
def leftUse : Addr := RepeatedSource.siteF false
def rightUse : Addr := RepeatedSource.siteF true
def input : SourceForkRequests.Request := ⟨owner,rightUse,[leftUse],[rightUse]⟩
def moving : Request := ⟨.source owner,rightUse,⟨[leftUse],[rightUse]⟩⟩
def key := (ProducerBindingTransport.key after 32 33).get (by decide +kernel)
def sockets : GroupedLambdaSockets.Sockets :=
  let axis := Branches.mk (moving.through false (.source object)).marks
    (moving.through true (.source object)).marks
  ⟨axis,axis⟩
theorem named : ProducerBindingTransport.key after 32 33 = some key := (Option.some_get _).symm
theorem input_request : SourceForkRequests.lookup RepeatedTrace.placement source 10 = some input := by decide +kernel

theorem actual_origins :
    FrozenSocketOrigins.locate graph key.1 = some (.front (.node .lam (.source object)) 0 moving) ∧
    FrozenSocketOrigins.locate graph key.2 = some (.front (.node .lam (.source object)) 1 moving) := by
  exact ⟨rfl,rfl⟩

theorem decoded : GroupedLambdaSockets.fromKey graph key = some sockets := by decide +kernel

/-- Source partition laws come from actual compiler lookup, not a test key. -/
theorem lexical : ∀ side use, use ∈ moving.uses.get side → Source.binderAt source use = some owner := by
  have truth := SourceForkRequests.truth input_request
  intro side use mem
  apply truth.lexical use
  cases side
  · exact List.mem_append_left _ mem
  · exact List.mem_append_right _ mem

theorem separated : ∀ use ∈ moving.uses.first, use ∉ moving.uses.second :=
  (SourceForkRequests.truth input_request).separate

/-- Every legal source history, of arbitrary length, lacks either crossing
binding. This statement includes snapshots with missing other cells. -/
theorem no_cross_wire (off : i ≠ j) (wire : SparseGroupedSource.Wire) :
    ¬ SparseGroupedSource.CellWire source sockets i j wire :=
  NativeCommSourceGroups.from_key_no_wire actual_origins.1 actual_origins.2 decoded lexical separated off wire

theorem no_partial_cross :
    ¬ PositiveReportSupport.OffDiagonal SparseBindingEvidence.allRows source graph key :=
  NativeCommSourceGroups.compiled_no_partial_cross input_request rfl actual_origins.1 actual_origins.2 decoded

def script : List Addr := [[]]
def snapshot : Development.Marked :=
  (FiniteSourceHistory.run (FiniteSourceHistory.initial source) script).get (by decide +kernel)
def rows := SparseGroupedSource.observe source snapshot sockets

theorem source_snapshot :
    FiniteSourceHistory.run (FiniteSourceHistory.initial source) script = some snapshot :=
  (Option.some_get _).symm

/-- A nonvacuous source report: contract the actual outer source redex once.
The report and its diagonal binding are checked before selecting any native fan rule. -/
theorem diagonal_report :
    SparseGroupedSource.reports source graph key script rows ∧ BindingChoice.select rows = some true := by
  refine ⟨⟨sockets,snapshot,decoded,source_snapshot,rfl,?_⟩,?_⟩
  · intro i j; cases i <;> cases j <;> decide +kernel
  · decide +kernel

theorem no_return : MultiOwnerBodyReturn.fromKey source graph key = none := rfl
theorem no_native : NativeBinderSocketRead.decode source graph key = none := rfl
theorem no_birth : BinderSocketBirth.decode source graph key = none := rfl
theorem no_copy (i : Bool) : DynamicCopySockets.pin graph key.1 i = none := rfl
theorem no_residual : GroupedResidualPins.decode graph key = none := rfl
theorem no_eager : EagerBodyPins.decode graph key = none := rfl

def cut : Addr := []
def window : LampingBinderCut.Window :=
  ⟨⟨⟨⟨[object],[leftUse]⟩,⟨[object],[rightUse]⟩⟩,
     ⟨⟨[object ++ [.body]],[leftUse]⟩,⟨[object ++ [.body]],[rightUse]⟩⟩⟩,.binder⟩

theorem actual_window : LampingBinderCut.window graph key = some window := rfl

theorem local_prefix_nil (checked : LocalCutHistory.check (LocalCutHistory.origins window) (initial source) ps = true) : ps = [] := by
  cases ps with
  | nil => rfl
  | cons a tail =>
    obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨u,fire,next⟩ := (Option.any_eq_true ..).mp h
    have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨u,fire⟩
    have choices : FiniteSourceHistory.redexAddresses (initial source) = [[],[.arg,.body]] := by decide +kernel
    rw [choices,List.mem_cons,List.mem_singleton] at mem
    have clr : LocalCutHistory.clear u (LocalCutHistory.origins window) = true := by
      cases tail with
      | nil => exact next
      | cons => exact (Bool.and_eq_true_iff.mp next).1
    rcases mem with rfl | rfl
    all_goals
      have actual := Option.some.inj fire
      subst u
      change false = true at clr
      contradiction
def localExposure : ResidualInitialCut.Exposure (initial source) := ⟨window,cut,snapshot,snapshot⟩
theorem initial_read : ResidualInitialCut.read graph key (initial source) = some localExposure := rfl

theorem local_report_fixed (reported : LocalCutHistory.reports source graph key ps table) :
    ps = [cut] ∧ table = LampingSourceTableReader.markings snapshot (window.rows source snapshot) := by
  obtain ⟨old,pre,s,e,found,checked,ran,read,path,value⟩ := reported
  cases Option.some.inj (actual_window.symm.trans found)
  obtain rfl := local_prefix_nil checked
  cases ran
  cases Option.some.inj (initial_read.symm.trans read)
  exact ⟨path,value⟩

theorem local_no_cross : ¬ PositiveReportSupport.OffDiagonal LocalCutHistory.reports source graph key := by
  rintro ⟨ps,table,reported,i,j,off,occupied⟩
  rw [(local_report_fixed reported).2] at occupied
  cases i <;> cases j
  · exact off rfl
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding (LampingSourceTableReader.markings snapshot (window.rows source snapshot)) false true) occupied
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding (LampingSourceTableReader.markings snapshot (window.rows source snapshot)) true false) occupied
  · exact off rfl
def exposure : LampingBinderCut.Exposure := ⟨window,cut,snapshot⟩
def initialRows := LampingSourceTableReader.markings snapshot (window.rows source snapshot)

theorem actual_exposure : InputGraphSocketBindings.exposure source graph key = some exposure := rfl

theorem input_rows (ct : source.Closed) :
    InputGraphSocketBindings.fromInput source (InputGraphBindingLookup.input source ct) exposure = initialRows := by
  rw [show InputGraphBindingLookup.input source ct = Source.binderAt source from funext (InputGraphBindingLookup.input_eq ct)]
  funext i j
  cases i <;> cases j <;> decide +kernel

theorem computed_fixed (reported : InputGraphSocketBindings.computed source graph key ps table) :
    ps = [cut] ∧ table = initialRows := by
  obtain ⟨ct,e,found,path,value⟩ := reported
  cases Option.some.inj (actual_exposure.symm.trans found)
  exact ⟨path,value.trans (input_rows ct)⟩

theorem computed_no_cross : ¬ PositiveReportSupport.OffDiagonal InputGraphSocketBindings.computed source graph key := by
  rintro ⟨ps,table,reported,i,j,off,occupied⟩
  rw [(computed_fixed reported).2] at occupied
  cases i <;> cases j
  · exact off rfl
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding initialRows false true) occupied
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding initialRows true false) occupied
  · exact off rfl


theorem no_graph_cross : ¬ PositiveReportSupport.OffDiagonal
    (GroupedLambdaSockets.reports GroupedSocketLamping.Graph) source graph key := by
  rintro ⟨ps,table,reported,i,j,off,occupied⟩
  obtain ⟨k,ans,_,found,_,seen,rfl⟩ := (GroupedSocketLamping.reports_iff closed).mp reported
  cases Option.some.inj (decoded.symm.trans found)
  obtain ⟨pre,rest,s,rs,_,ran,loc,read⟩ := seen i
  obtain ⟨h,wire⟩ := (FirstForkCertificate.cell_iff loc read).mp occupied
  exact no_cross_wire off _ ⟨pre,s,ran,NativeCommD0Grouped.scoped_wire ran wire⟩
theorem history_decoded : PortHistoryDecoder.decode graph key = some (.start (.body sockets)) := rfl

/-- No source history, including partially observed ones, gives an extra
crossing at this real contact. This is the original PortHistory relation. -/
theorem no_extra_cross :
    ¬ PositiveReportSupport.OffDiagonal
      (PortHistory.reports PortHistory.sourceRead PortHistoryDecoder.decode) source graph key := by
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

private theorem no_returns : ¬ BinderReturnReference.returns source graph key ps table := by
  rintro ((⟨⟨f,found,_⟩,_⟩ | ⟨p,_,found,_⟩) | ⟨f,_,_,_,_,_,found,_⟩)
  · rw [no_return] at found; cases found
  · have absent : IdentityCallerWindow.decode source graph key = none := rfl
    rw [absent] at found; cases found
  · rw [no_return] at found; cases found

/-- Every raw report at the actual compiled contact is cross-free, including
reports with missing cells and reports which select neither patch. -/
theorem no_raw_cross : ¬ PositiveReportSupport.OffDiagonal GeneralPortReference.raw source graph key := by
  rintro ⟨ps,table,((((((early|copied)|local_)|later)|body)|sp)|extra),i,j,off,occupied⟩
  · change BinderReturnReference.reports source graph key ps table at early
    rcases early with (((native_|initial_)|grouped)|ret)
    · rcases native_ with ⟨_,a,_,found,_⟩ | ⟨_,p,_,_,_,found,_⟩
      · rw [no_native] at found; cases found
      · rw [no_birth] at found; cases found
    · exact computed_no_cross ⟨ps,table,initial_,i,j,off,occupied⟩
    · exact no_graph_cross ⟨ps,table,grouped,i,j,off,occupied⟩
    · exact no_returns ret
  · exact CopiedReturnCalls.silent (j := false) (.inl (no_copy false)) copied
  · exact local_no_cross ⟨ps,table,local_,i,j,off,occupied⟩
  · obtain ⟨_,_,found,_⟩ := later
    rw [no_residual] at found; cases found
  · obtain ⟨_,_,_,_,_,found,_⟩ := body
    rw [no_eager] at found; cases found
  · exact no_partial_cross ⟨ps,table,sp,i,j,off,occupied⟩
  · exact no_extra_cross ⟨ps,table,extra,i,j,off,occupied⟩

/-- No raw or confirmed COMM report is possible at this key. -/
theorem no_raw_comm : ¬ SourceReportSchedules.Selects GeneralPortReference.raw source graph key false := by
  rintro ⟨ps,table,reported,selected⟩
  have occupied := (((BindingChoice.select_eq_some_iff ..).mp selected).2 false).mpr rfl false true
  exact no_raw_cross ⟨ps,table,reported,false,true,by decide,occupied.mp (Patch.supports_comm false true)⟩

/-- The diagonal table was independently calculated from one actual source
beta. Universal confirmation now ranges over the full GeneralPortReference. -/
theorem confirmed_report : GeneralPortReference.meaning source graph key script rows := by
  refine ⟨.inl (.inr (.inl diagonal_report.1)),?_⟩
  intro ps other reported i j occupied
  by_cases eq : i = j
  · subst j
    cases i <;> unfold BindingChoice.binding <;> decide +kernel
  · exact (no_raw_cross ⟨ps,other,reported,i,j,eq,occupied⟩).elim

theorem selects_iff (b : Bool) :
    SourceReportSchedules.Selects GeneralPortReference.meaning source graph key b ↔ b = true := by
  cases b with
  | false =>
    constructor
    · rintro ⟨ps,table,reported,selected⟩
      exact (no_raw_comm ⟨ps,table,reported.1,selected⟩).elim
    · intro h; cases h
  | true => exact ⟨fun _ => rfl,fun _ => ⟨script,rows,confirmed_report,diagonal_report.2⟩⟩


def complete := (CompleteMeetingKeys.key source after 32 33).get (by decide +kernel)
theorem complete_named : CompleteMeetingKeys.key source after 32 33 = some complete :=
  (Option.some_get _).symm

theorem lifted_choice (d : Bool) : SourceTableSemantics.Justifies reader source after 32 33 d ↔ d = true := by
  simp only [SourceTableSemantics.Justifies,reader,CompleteKeyReference.report_iff complete_named,
    SourceReportSchedules.reader,named,Option.some.injEq,exists_eq_left']
  exact selects_iff d

def frame : Frame := frameOf (fun _ _ _ => true) after 32 33 .dupPos .dupNeg
def next : RefState :=
  ⟨contract nativeSignature after.net 32 33 .dupPos .dupNeg
    ((nativeRhs true .dupPos .dupNeg).getD default),frame :: after.past⟩
theorem live : ActiveAt nativeSignature after.net 32 33 .dupPos .dupNeg := by
  unfold ActiveAt Net.HasWire
  decide +kernel

theorem public_ann : SourceTableSemantics.Fires reader source after frame next := by
  have edge : RefFire (fun _ _ _ => true) after frame next := .fire live (by rfl)
  apply SourceTableSemantics.of_justified edge
  intro bit paid
  exact (lifted_choice bit).mpr (Option.some.inj paid).symm

theorem public_prefix :
    ∃ fs, Schedule.Trace (SourceTableSemantics.Fires reader source) fs
      RepeatedTrace.initial next ∧ fs.length = 10 := by
  obtain ⟨fs,pre,len⟩ := RepeatedBirthPublicComm.public_prefix_comm
  exact ⟨fs ++ [frame],pre.append (.cons public_ann .nil),by simp [len]⟩

end S8S10.PortOrigin.RepeatedSuffixAnn
