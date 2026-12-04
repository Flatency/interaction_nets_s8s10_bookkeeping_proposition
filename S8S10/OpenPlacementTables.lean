import S8S10.OpenPlacementResult
import S8S10.LambdaFrontBinding
import S8S10.ReplicaEagerMachine
import S8S10.OpenResidualWindow
import S8S10.OpenWindowFronts

namespace S8S10.PortOrigin.OpenPlacementTables

open Source (openSource)
open ProducerBindingTransport (Key key)
open OpenLocalHistory (innerFirst)
open TraceSourceJoin (contacts)
open OpenPlacementResult (finish)

/-- This script contracts the inner substitution, then the outer application.
    The marked snapshot retains variable and binder occurrences of both. -/
abbrev snapshot := OpenWindowFronts.snapshot

def tables (g : Net Tag) (k : Key) : List FanJointWitness.Cells :=
  [LambdaFrontBinding.direct g snapshot k, LambdaFrontBinding.afterComm g snapshot k,
    OpenResidualWindow.table g k innerFirst]

/-- A body front with a fixed inner use can read the saved outer windows
    from the supplied script even when they never coexist in one term. -/
def Supported (g : Net Tag) (pair : Key) (xs : List Source.Addr) (rows : FanJointWitness.Cells) : Prop :=
  (xs = innerFirst ∧ rows ∈ tables g pair) ∨
    (OpenLocalHistory.Exposes xs ∧ ∃ k : OpenWindowFronts.Front,
      rows = OpenWindowFronts.table k.layout g pair (fun _ => xs)) ∨
    ∃ col, OpenResidualSource.Column g pair col ∧ OpenLocalHistory.Exposes xs ∧ rows = OpenResidualWindow.table g pair xs

theorem representative (h : Supported g pair xs rows) (picked : BindingChoice.select rows = some d) :
    ∃ other ∈ tables g pair, BindingChoice.select other = some d := by
  rcases h with ⟨_,member⟩ | ⟨seen,k,rfl⟩ | ⟨col,layout,seen,rfl⟩
  · exact ⟨_,member,picked⟩
  · refine ⟨_,?_,(OpenWindowFronts.choice (scripts := fun _ => xs) seen k.layout g pair).symm.trans picked⟩
    cases k <;> simp [tables,OpenWindowFronts.Front.layout]
  · have choice := OpenResidualWindow.column_choice layout seen
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
      (OpenResidualWindow.column_choice layout OpenLocalHistory.orders_expose.1).trans (choice.symm.trans picked)⟩

def Read : SourceTableSemantics.Reader := fun t r p n xs rows =>
  t = openSource ∧ HistoryOracle.LiveFan r p n ∧
    ∃ pair, key r p n = some pair ∧ Supported r.initialNet pair xs rows

/-- The comparison with the recorded firing occurs only in the audit.
    Every successful table must agree, including overlapping readers. -/
def check (c : SourceHistoryJoin.Contact) := (key c.state c.positive c.negative).any fun pair =>
  let choices := (tables c.state.initialNet pair).map BindingChoice.select
  choices.all (fun choice => choice.all (· == c.answer)) &&
    (choices.contains (some c.answer) || ReplicaEagerMachine.search.lookup 2 c.state c.positive c.negative == some c.answer)

def audit (A : Placement) := (finish A).any fun z => (contacts [] z.past.reverse).all check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_checked : (AffinePlacements.markings openSource).all
    (fun ps => audit (AffinePlacements.place ps)) = true := by decide +kernel

theorem audited (found : finish A = some z) (member : c ∈ contacts [] z.past.reverse) : check c = true := by
  obtain ⟨ps,mem,same⟩ := AffinePlacements.covers openSource A
  have hit := List.all_eq_true.mp all_checked ps mem
  have start : refInit (AffinePlacements.place ps) openSource = refInit A openSource :=
    congrArg (fun g => RefState.mk g []) same
  have donor := (congrArg (ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 40) start).trans found
  exact List.all_eq_true.mp (by simpa [audit,finish,donor] using hit :
    (contacts [] z.past.reverse).all check = true) _ member

end S8S10.PortOrigin.OpenPlacementTables
