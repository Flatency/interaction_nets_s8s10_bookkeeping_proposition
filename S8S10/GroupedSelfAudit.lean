import S8S10.ResidualCutStandard
namespace S8S10.PortOrigin.GroupedSelfAudit
open Source (Addr)
open GroupedLambdaSockets (locate read cells At reports fromKey)
open FiniteSourceHistory (run initial)
open ProducerBindingTransport (key)
open SourceReportSchedules (Selects reader)
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000
def erased : Term := .app (.lam (.lam (.var 0))) (.var 1)
def inner : Term := .lam erased
def arg : Term := .lam (.app (.lam (.app (.var 0) (.var 0))) inner)
def outer : Term := .lam (.lam (.app (.app (.var 0) (.var 1)) (.var 1)))
def src := Term.app outer arg
abbrev start := refInit Source.openPlace src
def moves : List Trace.Move := [⟨1,0,.lapp,.nfrcNeg⟩,⟨2,18,.lam,.app⟩,⟨9,8,.lam,.app⟩,⟨7,6,.lam,.dupNeg⟩,⟨12,11,.lam,.dupNeg⟩]
def meeting := Trace.runScript start moves
def pair := (key meeting 22 27).get (by decide +kernel)
def tickets := (fromKey start.net pair).get (by decide +kernel)
def prefix_ : List Addr := [Source.innerRedex,[]]
def cut (row col : Bool) : Addr := (if row then [.body,.arg] else [.body,.fn,.arg]) ++ [.body,if col then .arg else .fn,.body]
def script (ann : Bool) := prefix_ ++ (if ann then [cut false true,cut true false] else [])

theorem closed : src.Closed := by simp [src,outer,arg,inner,erased,Term.Closed,Term.Scoped]

theorem reached (o : Oracle) : Schedule.Steps (RefStep o) 5 start meeting :=
  Trace.script_reachable o start moves (by decide +kernel)

theorem named : key meeting 22 27 = some pair := (Option.some_get _).symm
theorem decoded : fromKey start.net pair = some tickets := (Option.some_get _).symm
theorem origins : (22,.dupPos) ∈ meeting.net.nodes ∧ (27,.dupNeg) ∈ meeting.net.nodes ∧
    ¬ HistoryOracle.LiveFan meeting 22 27 := by decide +kernel

/-- Both endpoints come from the same native history. Its first five
    interactions require no source fan decision. -/
theorem legal (R : SourceTableSemantics.Reader) : Schedule.Trace (SourceTableSemantics.Fires R src)
    meeting.past.reverse start meeting := by
  obtain ⟨fs,path,_⟩ := (reached (fun _ _ _ => false)).labels
  have hist : meeting.past = fs.reverse := by simpa [start,refInit] using FixedReference.past_of_trace path
  have same : fs = meeting.past.reverse := by simp [hist]
  subst fs
  apply SourceTableSemantics.realize path
  intro c mem
  change c ∈ TraceSourceJoin.contacts [] meeting.past.reverse at mem
  have nil : TraceSourceJoin.contacts [] meeting.past.reverse = [] := rfl
  simp [nil] at mem

private def snapshot (ann : Bool) := (run (initial src) (script ann)).get (by cases ann <;> decide +kernel)

private def rows (ann i : Bool) := (locate src (snapshot ann) tickets i).get (by cases ann <;> cases i <;> decide +kernel)
private def answers (ann i : Bool) := (read (rows ann i) (snapshot ann)).get (by cases ann <;> cases i <;> decide +kernel)
def table (ann : Bool) := cells (answers ann)

theorem evidence (ann : Bool) : reports At src start.net pair (script ann) (table ann) :=
  ⟨tickets,answers ann,snapshot ann,decoded,(Option.some_get _).symm,
    fun i => ⟨script ann,[],snapshot ann,rows ann i,by simp,(Option.some_get _).symm,
      (Option.some_get _).symm,(Option.some_get _).symm⟩,rfl⟩

theorem occupancy (ann i j : Bool) : ((table ann i j).map List.length) =
    some (if !ann || i == j then 1 else 0) := by
  cases ann <;> cases i <;> cases j <;> decide +kernel

theorem choice (ann : Bool) : BindingChoice.select (table ann) = some ann := by cases ann <;> decide +kernel

/-- The same pair of coexisting producers has two opposed readings. The
    ANN history extends the COMM history by erasures in opposite copies. -/
theorem conflict : OldReaderConflicts.Conflict BinderSubtreeReference.sourceRows src start.net pair :=
  ⟨⟨_,_,evidence false,choice false⟩,⟨_,_,evidence true,choice true⟩⟩

theorem union_conflict : OldReaderConflicts.Conflict ResidualCutReference.reports src start.net pair := by
  have input := Readback.graphInput_compile Source.openPlace closed
  have old := (OldReaderConflicts.conflict_iff closed input).mpr (Or.inr conflict)
  have copied (b) (h : Selects BinderReturnReference.reports src start.net pair b) :
      Selects CopiedReturnReference.reports src start.net pair b := (SharedInputGraphSpec.selects_add ..).mpr (.inl h)
  exact (ResidualCutReference.conflict_iff closed input).mpr ⟨copied _ old.1,copied _ old.2⟩

/-- A producer key can be read from the native state without its principals
    being wired together. Hence this statement has no live-site premise. -/
theorem both_justified (b : Bool) : SourceTableSemantics.Justifies (reader ResidualCutReference.reports) src meeting 22 27 b := by
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps (reached (fun _ _ _ => false))]
  cases b with
  | false => exact union_conflict.1
  | true => exact union_conflict.2

end S8S10.PortOrigin.GroupedSelfAudit
