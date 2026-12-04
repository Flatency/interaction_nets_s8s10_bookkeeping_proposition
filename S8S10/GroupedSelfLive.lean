import S8S10.ResidualCutStandard
namespace S8S10.PortOrigin.GroupedSelfLive
open Source (Addr)
open GroupedLambdaSockets (locate read cells At reports fromKey)
open FiniteSourceHistory (run initial)
open ProducerBindingTransport (key)
open SourceReportSchedules (Selects reader)
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000
/-- In the body of λx, (λc. λw. c) x can be copied before or after
    its contraction. Contracting it connects x to the inner λ body. -/
def gated : Term := .app (.lam (.lam (.var 1))) (.var 0)
def arg : Term := .lam (.app (.lam (.app (.var 0) (.var 0))) gated)
def outer : Term := .lam (.lam (.app (.app (.var 0) (.var 1)) (.var 1)))
def src := Term.app outer arg
def place : Placement := fun p => p == Source.innerRedex || p == Source.innerRedex ++ [.arg]
abbrev start := refInit place src
def moves : List Trace.Move := [⟨1,0,.lapp,.nfrcNeg⟩,⟨2,16,.lam,.app⟩,⟨13,12,.lam,.app⟩,⟨9,8,.lam,.app⟩,⟨7,6,.lam,.dupNeg⟩,⟨14,11,.lam,.dupNeg⟩]
def meeting := Trace.runScript start moves
def pair := (key meeting 20 25).get (by decide +kernel)
def tickets := (fromKey start.net pair).get (by decide +kernel)
def prefix_ : List Addr := [Source.innerRedex,[]]
def cut (row col : Bool) : Addr := (if row then [.body,.arg] else [.body,.fn,.arg]) ++ [.body,if col then .arg else .fn]
def script (ann : Bool) := prefix_ ++ [cut false false,cut true true] ++ (if ann then [] else [cut false true,cut true false])
theorem closed : src.Closed := by simp [src,outer,arg,gated,Term.Closed,Term.Scoped]

theorem reached (o : Oracle) : Schedule.Steps (RefStep o) 6 start meeting :=
  Trace.script_reachable o start moves (by decide +kernel)

theorem named : key meeting 20 25 = some pair := (Option.some_get _).symm
theorem decoded : fromKey start.net pair = some tickets := (Option.some_get _).symm
theorem live : HistoryOracle.LiveFan meeting 20 25 := by decide +kernel

/-- Both endpoints come from the same native history. Its first six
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
    COMM history extends the ANN history by opening the other two copies. -/
theorem conflict : OldReaderConflicts.Conflict BinderSubtreeReference.sourceRows src start.net pair :=
  ⟨⟨_,_,evidence false,choice false⟩,⟨_,_,evidence true,choice true⟩⟩

theorem union_conflict : OldReaderConflicts.Conflict ResidualCutReference.reports src start.net pair :=
  (ResidualCutStandard.conflict_iff closed (Readback.graphInput_compile place closed)).mpr (Or.inr conflict)

open SourceTableSemantics (Justifies Fires)
open ReachableSourceReference (closedInputs Represents)
open SourceDecisionView (Site Collision)

theorem justified (b : Bool) : Justifies (reader ResidualCutReference.reports) src meeting 20 25 b := by
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps (reached (fun _ _ _ => false))]
  cases b with
  | false => exact union_conflict.1
  | true => exact union_conflict.2

/-- Any extension that retains these two selected bits inherits the
    collision on a live site. No earlier fan admission is required. -/
def waiting (D : SourceReportSchedules.Reports) : Site (reader D) closedInputs :=
  ⟨place,src,closed,meeting.past.reverse,meeting,20,25,legal _,live⟩

def collision_of (D : SourceReportSchedules.Reports) (picks : ∀ b, Selects D src start.net pair b)
    (view : SourceDecisionView.View K) : Collision (reader D) closedInputs view := by
  have ok (b : Bool) : (waiting D).allows b := by
    change Justifies (reader D) src meeting 20 25 b
    rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps (reached (fun _ _ _ => false))]
    exact picks b
  exact ⟨waiting D,waiting D,rfl,ok true,ok false⟩

def collision (view : SourceDecisionView.View K) : Collision (reader ResidualCutReference.reports) closedInputs view :=
  collision_of _ (fun b => by cases b with | false => exact union_conflict.1 | true => exact union_conflict.2) view

theorem no_oracle (o : Oracle) : ¬ Represents (reader ResidualCutReference.reports) closedInputs o := by
  intro ok
  have fixed := ReachableSourceReference.represents_iff.mp ok (waiting ResidualCutReference.reports)
  exact Bool.noConfusion (((fixed false).mp (justified false)).symm.trans ((fixed true).mp (justified true)))

theorem no_reconciliation : ¬ NamedFanAgreement.Reconciles ResidualCutReference.reports closedInputs := by
  intro h
  exact Bool.noConfusion (NamedFanAgreement.necessary h (waiting ResidualCutReference.reports) (justified false) (justified true))

theorem no_sites : ¬ ResidualCutStandard.Sites := fun ok => no_reconciliation (ResidualCutStandard.sites_iff.mp ok).2

theorem no_standard (obs : ReferenceObservation) : ¬ ResidualCutStandard.Standard obs := fun h => no_sites h.sites

/-- Independent of any policy, the two distinct labelled native rewrites
    at the same principal pair can both be fired by this report reader. -/
theorem fire (b : Bool) : Fires (reader ResidualCutReference.reports) src meeting
    (frameOf (fun _ _ _ => b) meeting 20 25 .dupPos .dupNeg)
    (NativeCoverageTree.next (fun _ _ _ => b) meeting ⟨20,25,.dupPos,.dupNeg⟩) := by
  apply SourceTableSemantics.of_justified (NativeCoverageTree.next_fire (m := ⟨20,25,.dupPos,.dupNeg⟩) ((First.mem_moves ..).mpr live))
  intro d _
  exact justified d

theorem graph_evidence (b : Bool) :
    reports GroupedSocketLamping.Graph src start.net pair (script b) (table b) :=
  (GroupedSocketLamping.reports_iff closed).mpr (evidence b)

/-- Seven leftmost beta steps reach the normal form λz. z I I. -/
def nf : Term := .lam (.app (.app (.var 0) (.lam (.var 0))) (.lam (.var 0)))

private def reduct (k : Nat) := Nat.repeat (fun (t : Term) => t.nextBeta.getD t) k src

theorem normalized : src.NormalFormOf nf := by
  apply LampingFrozenCompleteness.normalFormOf_iff.mpr
  refine ⟨rfl,7,?_⟩
  have each : ∀ n : Fin 7, (reduct n.val).nextBeta = some (reduct (n.val+1)) := by decide +kernel
  exact .cons (each 0) (.cons (each 1) (.cons (each 2) (.cons (each 3) (.cons (each 4)
    (.cons (each 5) (.cons (each 6) .nil))))))

theorem no_oracle_extension (D : SourceReportSchedules.Reports)
    (keeps : ∀ b, Selects BinderSubtreeReference.sourceRows src start.net pair b → Selects D src start.net pair b)
    (o : Oracle) : ¬ Represents (reader D) closedInputs o := by
  intro ok
  have clash := collision_of D (fun b => keeps b (by cases b with | false => exact conflict.1 | true => exact conflict.2)) o
  exact clash.no_exact _root_.id (fun s b => (ReachableSourceReference.represents_iff.mp ok) s b)

end S8S10.PortOrigin.GroupedSelfLive
