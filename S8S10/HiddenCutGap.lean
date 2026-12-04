import S8S10.LampingReferenceStandard

namespace S8S10.PortOrigin.HiddenCutGap

open ReferenceExamples (idTerm dupTerm)
open SourceReportSchedules (Selects reader)
open ProducerBindingTransport (key)
open SourceTableSemantics (Fires Justifies)
open CopiedReturnReference (reports)
open ReachableSourceReference (closedInputs)

/-- (I D) F, where F returns its two inputs in reversed application order. -/
def operand : Term := .lam (.lam (.app (.var 0) (.var 1)))
def source := Term.app (.app idTerm dupTerm) operand
def result := Term.lam (.app (.var 0) operand)
abbrev eager : Placement := fun _ => true
abbrev seed := refInit eager source

theorem closed : source.Closed := by simp [source,operand,idTerm,dupTerm,Term.Closed,Term.Scoped]
theorem normalized : source.NormalFormOf result := by
  apply LampingFrozenCompleteness.normalFormOf_iff.mpr
  refine ⟨rfl,3,.cons (show source.nextBeta = some (.app dupTerm operand) from rfl) ?_⟩
  exact .cons (show (Term.app dupTerm operand).nextBeta = some (.app operand operand) from rfl)
    (.cons (show (Term.app operand operand).nextBeta = some result from rfl) .nil)

def script : List Trace.Move :=
  [⟨3,2,.lam,.app⟩,⟨4,1,.lam,.app⟩,⟨7,6,.lam,.dupNeg⟩,⟨10,5,.lam,.app⟩,
   ⟨8,13,.lam,.dupNeg⟩,⟨14,0,.lam,.nfrcNeg⟩,⟨16,9,.dupPos,.app⟩]
def endpoint := Trace.runScript seed script
def producer := (key endpoint 12 23).get (by decide +kernel)
theorem named : key endpoint 12 23 = some producer := (Option.some_get _).symm
theorem native_path (o : Oracle) : Schedule.Steps (RefStep o) 7 seed endpoint :=
  Trace.script_reachable o seed script (by decide +kernel)
theorem live : HistoryOracle.LiveFan endpoint 12 23 := by decide +kernel
theorem initial_net : endpoint.initialNet = compileRoot eager source := RefState.initialNet_of_steps (native_path (fun _ _ _ => false))

def frames := endpoint.past.reverse
theorem no_fans : TraceSourceJoin.contacts [] frames = [] := rfl

/-- This native prefix is justified by *every* reader, even an empty one. -/
theorem legal (R : SourceTableSemantics.Reader) : Schedule.Trace (Fires R source) frames seed endpoint := by
  obtain ⟨fs,path,_⟩ := (native_path (fun _ _ _ => false)).labels
  have hist : endpoint.past = fs.reverse := by simpa [seed,refInit] using FixedReference.past_of_trace path
  have same : fs = frames := by simp [frames,hist]
  subst fs
  apply SourceTableSemantics.realize path
  intro c mem
  change c ∈ TraceSourceJoin.contacts [] frames at mem
  rw [no_fans] at mem
  contradiction

theorem missing : ReturnCoverageAudit.missing source (compileRoot eager source) producer = true ∧
    DynamicCopySockets.pin (compileRoot eager source) producer.1 false = none := by decide +kernel

theorem no_report (xs w) : ¬ reports source (compileRoot eager source) producer xs w := by
  rintro (old|copy)
  · exact ReturnCoverageAudit.missing_no_report closed missing.1 old
  · have h := (CopiedPinSeparation.pins_defined copy false false).1
    simp [missing.2] at h

theorem no_answer (d : Bool) : ¬ Justifies (reader reports) source endpoint 12 23 d := by
  rw [SharedInputGraphSpec.named _ named,initial_net]
  exact fun ⟨xs,w,read,_⟩ => no_report xs w read

theorem not_covered : ¬ SourceDecisionView.Covered (reader reports) closedInputs := by
  intro h
  let s : SourceDecisionView.Site (reader reports) closedInputs :=
    ⟨_,source,closed,frames,endpoint,12,23,legal _,live⟩
  obtain ⟨d,ans⟩ := h s
  exact no_answer d ans

theorem no_oracle (o : Oracle) : ¬ ReachableSourceReference.Represents (reader reports) closedInputs o := by
  intro rep
  exact not_covered (fun s => ⟨_,(ReachableSourceReference.represents_iff.mp rep s _).mpr rfl⟩)

/-- The parameterized semantic contract remains meaningful; this concrete
    finite-history report union is not a total reference instance. -/
theorem no_standard (obs : ReferenceObservation) : ¬ LampingReferenceStandard.Standard obs := by
  intro h
  obtain ⟨o,rep,_⟩ := (LampingReferenceStandard.reference_iff obs).mpr h
  exact no_oracle o rep

end S8S10.PortOrigin.HiddenCutGap
