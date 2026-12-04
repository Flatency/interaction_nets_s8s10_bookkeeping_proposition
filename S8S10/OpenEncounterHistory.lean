import S8S10.OpenFrontSchedules
import S8S10.OpenResidualHistories
import S8S10.SourceSocketHistory

namespace S8S10.PortOrigin.OpenEncounterHistory

open Source (Addr openSource)
open OpenLocalHistory (innerFirst window)
open IdentityOperandCells (mapCells)
open OpenWindowFronts (Front normalize)
open ProducerBindingTransport (Key key)
open SocketCausality (Tree)
open FanJointWitness (Cells)
open OpenPlacementResult (finish)

inductive Encounter where
  | socket (s : SourceSocketHistory.Socket)
  | column
  | front (kind : Front)

private def fork (g : Net Tag) (pair : Key) : Option Encounter := do
  let ⟨.front m rows,_⟩ ← DynamicBinderAncestry.parse g pair.1 | none
  let ⟨.fork cols,_⟩ ← DynamicBinderAncestry.parse g pair.2 | none
  return .socket (.fork ⟨m,rows,cols⟩)

private def frozen (g : Net Tag) (pair : Key) : Option Encounter := do
  let s ← FrozenFanContact.births pair.1 pair.2
  return .socket (.frozen (← FrozenFanContact.describe g s))

private def eager (g : Net Tag) (pair : Key) : Option Encounter := do
  let .output a _ _ _ := pair.1 | none
  let c := if a.negative == .app then LastCopyEagerContact.Contact.bodyReturn else .argument
  let s ← LastCopyEagerContact.births c pair.1 pair.2
  return .socket (.eager (← LastCopyEagerContact.describe g s) c)

/-- Producer geometry chooses the lexical query. Neither source observations
    nor the proposed or recorded pairing enter this recognition. -/
def locate (g : Net Tag) (pair : Key) : Option Encounter :=
  fork g pair <|> frozen g pair <|> eager g pair <|>
    ((OpenResidualSource.coordinates g pair false false).map fun _ => .column) <|>
    (OpenFrontSchedules.front pair.1).map Encounter.front

def Encounter.reference (g : Net Tag) (pair : Key) : Encounter → Cells
  | .socket s => s.cells (FiniteSourceHistory.initial openSource)
  | .column => OpenResidualHistories.table g pair (fun _ => innerFirst)
  | .front k => LambdaFrontBinding.scan k.layout g OpenWindowFronts.snapshot pair

def Encounter.read (g : Net Tag) (pair : Key) (scripts : Bool → List Addr) : Encounter → Cells
  | .socket s => SourceSocketHistory.table s openSource scripts
  | .column => OpenResidualHistories.table g pair scripts
  | .front k => OpenWindowFronts.table k.layout g pair scripts

/-- All exposed source histories preserve every binding entry, including
    multiplicities. In the socket case the unprojected marks already agree. -/
theorem normalized (plan : Encounter) (ready : ∀ i j, (plan.reference g pair i j).isSome = true)
    (seen : ∀ i, (window (scripts i) i).isSome = true) :
    mapCells normalize (plan.read g pair scripts) = mapCells normalize (plan.reference g pair) := by
  cases plan with
  | socket s => exact congrArg (mapCells normalize) (SourceSocketHistory.saved s
      (fun i => SourceSocketHistory.window_run (seen i)) ready)
  | column => exact OpenResidualHistories.across seen (ys := fun _ => innerFirst) OpenLocalHistory.orders_expose.1 g pair
  | front k => exact OpenWindowFronts.normalized_table seen k.layout g pair

private def check (c : SourceHistoryJoin.Contact) : Bool := (key c.state c.positive c.negative).any fun pair =>
  (locate c.state.initialNet pair).any fun plan =>
    BindingChoice.select (plan.reference c.state.initialNet pair) == some c.answer

private def audit (A : Placement) := (finish A).any fun z => (TraceSourceJoin.contacts [] z.past.reverse).all check

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_markings : (AffinePlacements.markings openSource).all
    (fun ps => audit (AffinePlacements.place ps)) = true := by decide +kernel

theorem checked (found : finish A = some z) (member : c ∈ TraceSourceJoin.contacts [] z.past.reverse) :
    ∃ pair plan, key c.state c.positive c.negative = some pair ∧ locate c.state.initialNet pair = some plan ∧
      BindingChoice.select (plan.reference c.state.initialNet pair) = some c.answer := by
  obtain ⟨ps,mem,same⟩ := AffinePlacements.covers openSource A
  have test := List.all_eq_true.mp all_markings ps mem
  have start : refInit (AffinePlacements.place ps) openSource = refInit A openSource :=
    congrArg (fun g => RefState.mk g []) same
  have donor : finish (AffinePlacements.place ps) = some z :=
    (congrArg (ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 40) start).trans found
  have yes := List.all_eq_true.mp (by simpa only [audit,donor,Option.any_some] using test :
    (TraceSourceJoin.contacts [] z.past.reverse).all check = true) _ member
  cases h : key c.state c.positive c.negative with
  | none => simp [check,h] at yes
  | some pair =>
    cases site : locate c.state.initialNet pair with
    | none => simp [check,h,site] at yes
    | some plan => exact ⟨pair,plan,rfl,site,by simpa [check,h,site] using yes⟩

end S8S10.PortOrigin.OpenEncounterHistory
