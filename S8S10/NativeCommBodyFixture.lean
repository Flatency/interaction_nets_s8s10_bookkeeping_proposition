import S8S10.NativeCommSourceGroups
import S8S10.NativeAnnLastWitness

namespace S8S10.PortOrigin.NativeCommBodyFixture
open NativeAnnLastWitness (s0 s4 source)
open Source (Addr)
open GroupedRequestOrigins (History Request)

def owner : Addr := [.body,.body,.body,.fn]
def object : Addr := [.body,.body,.body,.arg]
def leftUse : Addr := owner ++ [.body,.fn,.arg,.fn]
def rightUse : Addr := owner ++ [.body,.arg,.fn]
def input : SourceForkRequests.Request := ⟨owner,rightUse,[leftUse],[rightUse]⟩
def moving : Request := ⟨.source owner,rightUse,⟨[leftUse],[rightUse]⟩⟩
def key : ProducerBindingTransport.Key :=
  let lam := SocketCausality.Tree.input (.lambda object)
  let fan := SocketCausality.Tree.input (.fork owner rightUse)
  (.output (actionOf .lam .dupNeg false) 2 lam fan,
   .output (actionOf .lam .dupNeg false) 3 lam fan)
def sockets : GroupedLambdaSockets.Sockets :=
  let axis := Branches.mk (moving.through false (.source object)).marks
    (moving.through true (.source object)).marks
  ⟨axis,axis⟩

/-- A genuine four-step compiled prefix; no fan choice has occurred. -/
theorem compiled_prefix : Schedule.Steps (RefStep NativeAnnLastWitness.oracle) 4
    (refInit (fun _ => true) source) s4 :=
  (show Schedule.Trace (RefFire NativeAnnLastWitness.oracle)
    [NativeAnnLastWitness.f0,NativeAnnLastWitness.f1,NativeAnnLastWitness.f2,NativeAnnLastWitness.f3] s0 s4 from
    .cons NativeAnnLastWitness.fire0 (.cons NativeAnnLastWitness.fire1
      (.cons NativeAnnLastWitness.fire2 (.cons NativeAnnLastWitness.fire3 .nil)))).steps

theorem named : ProducerBindingTransport.key s4 14 15 = some key := by decide +kernel

theorem input_request : SourceForkRequests.lookup (fun _ => true) source 10 = some input := by decide +kernel

theorem actual_origins :
    FrozenSocketOrigins.locate s0.net key.1 = some (.front (.node .lam (.source object)) 0 moving) ∧
    FrozenSocketOrigins.locate s0.net key.2 = some (.front (.node .lam (.source object)) 1 moving) := by
  exact ⟨rfl,rfl⟩

theorem decoded : GroupedLambdaSockets.fromKey s0.net key = some sockets := by decide +kernel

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
    ¬ PositiveReportSupport.OffDiagonal SparseBindingEvidence.allRows source s0.net key :=
  NativeCommSourceGroups.compiled_no_partial_cross input_request rfl actual_origins.1 actual_origins.2 decoded

def script : List Addr := [[.body,.body,.body]]
def snapshot : Development.Marked :=
  (FiniteSourceHistory.run (FiniteSourceHistory.initial source) script).get (by decide +kernel)
def rows := SparseGroupedSource.observe source snapshot sockets

theorem source_snapshot :
    FiniteSourceHistory.run (FiniteSourceHistory.initial source) script = some snapshot :=
  (Option.some_get _).symm

/-- A nonvacuous source report: contract the actual outer source redex once.
The report and its diagonal binding are checked before selecting any native fan rule. -/
theorem diagonal_report :
    SparseGroupedSource.reports source s0.net key script rows ∧ BindingChoice.select rows = some true := by
  refine ⟨⟨sockets,snapshot,decoded,source_snapshot,rfl,?_⟩,?_⟩
  · intro i j; cases i <;> cases j <;> decide +kernel
  · decide +kernel

/-- The existing confirmed sparse reader admits this ANN source report,
including its universal check against incomplete source reports.
This is NOT yet confirmation for the larger GeneralPortReference union. -/
theorem confirmed_sparse_report :
    PositiveReportSupport.confirmed SparseBindingEvidence.allRows source s0.net key script rows := by
  refine ⟨Or.inl diagonal_report.1,?_⟩
  intro ps other read i j occupied
  by_cases eq : i = j
  · subst j
    cases i <;> unfold BindingChoice.binding <;> decide +kernel
  · exact (no_partial_cross ⟨ps,other,read,i,j,eq,occupied⟩).elim

/-- The old contact is reached under EVERY source reader, hence also D0:
all four frames are non-fan interactions and require no pairing report. -/
theorem public_prefix (R : SourceTableSemantics.Reader) :
    Schedule.Trace (SourceTableSemantics.Fires R source)
      [NativeAnnLastWitness.f0,NativeAnnLastWitness.f1,NativeAnnLastWitness.f2,NativeAnnLastWitness.f3] s0 s4 := by
  apply Schedule.Trace.cons (SourceTableSemantics.of_justified NativeAnnLastWitness.fire0 ?_)
  · apply Schedule.Trace.cons (SourceTableSemantics.of_justified NativeAnnLastWitness.fire1 ?_)
    · apply Schedule.Trace.cons (SourceTableSemantics.of_justified NativeAnnLastWitness.fire2 ?_)
      · apply Schedule.Trace.cons (SourceTableSemantics.of_justified NativeAnnLastWitness.fire3 ?_)
        · exact .nil
        · intro b h; cases h
      · intro b h; cases h
    · intro b h; cases h
  · intro b h; cases h

/-- Actual source-admitted ANN for the confirmed sparse subreader, not for
all GeneralPortReference branches. The admission uses the proven report. -/
theorem sparse_admitted_ann :
    SourceTableSemantics.Fires
      (SourceReportSchedules.reader (PositiveReportSupport.confirmed SparseBindingEvidence.allRows))
      source s4 NativeAnnLastWitness.f4 NativeAnnLastWitness.s5 := by
  apply SourceTableSemantics.of_justified NativeAnnLastWitness.fire4
  intro b h
  change some true = some b at h
  cases h
  have initial : s4.initialNet = s0.net := by decide +kernel
  exact ⟨script,rows,⟨key,named,initial.symm ▸ confirmed_sparse_report⟩,diagonal_report.2⟩

end S8S10.PortOrigin.NativeCommBodyFixture
