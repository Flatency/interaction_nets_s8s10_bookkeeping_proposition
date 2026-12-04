import S8S10.LambdaSocketRows
import S8S10.DescendantWindowSpec
import S8S10.FrozenSocketOrigins

namespace S8S10.PortOrigin.SocketRowHistory

open LambdaSocketRows (Sockets Row Answer locate now later cells)
open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (initial run)
open SourceReportSchedules (Reports reader)
open ProducerBindingTransport (Key)
open ReachableSourceReference (Represents closedInputs)
open SourceTableReference (paired)

/-- Read a front's generating socket and both use sites from the native RHS.
    Ambiguous or grouped addresses are outside this particular decoder. -/
def front (g : Net Tag) (tree : SocketCausality.Tree) (aux : Nat) : Option (Branches Mark) := do
  let .front (.node .lam h) output req ← FrozenSocketOrigins.locate g tree | none
  guard (output == aux)
  let [obj] := h.marks | none
  let q ← FrozenSocketOrigins.reqMarks req
  let [l] := q.uses.first | none
  let [r] := q.uses.second | none
  return ⟨Lineage.inserted l obj,Lineage.inserted r obj⟩

def fromKey (g : Net Tag) (k : Key) : Option Sockets := do
  return ⟨← front g k.1 0,← front g k.2 1⟩

/-- A row may be exposed at any prefix of this one source history. -/
def At (t : Term) (k : Sockets) (xs : List Addr) (i : Bool) (a : Answer) : Prop :=
  ∃ pre rest s row, xs = pre ++ rest ∧ run (initial t) pre = some s ∧
    locate t s k i = some row ∧ now row s = some a

/-- Observe a row using complete surviving descendants some time after its
    sockets were first identified. Both observations occur on the same script. -/
def Later (t : Term) (k : Sockets) (xs : List Addr) (i : Bool) (a : Answer) : Prop :=
  ∃ pre delay rest s row u, xs = pre ++ delay ++ rest ∧ run (initial t) pre = some s ∧
    locate t s k i = some row ∧ run s delay = some u ∧ later row s u = some a

theorem later_iff (ct : t.Closed) : Later t k xs i a ↔ At t k xs i a := by
  constructor
  · rintro ⟨pre,delay,rest,s,row,u,rfl,start,found,go,seen⟩
    exact ⟨pre,delay ++ rest,s,row,List.append_assoc ..,start,found,
      ((LambdaSocketRows.delayed_iff ct start go).mp seen).1⟩
  · rintro ⟨pre,rest,s,row,rfl,start,found,seen⟩
    exact ⟨pre,[],rest,s,row,s,by simp,start,found,rfl,(LambdaSocketRows.immediate ct start).symm ▸ seen⟩

abbrev Observation := Term → Sockets → List Addr → Bool → Answer → Prop
def reports (how : Observation) : Reports := fun t g k xs rows =>
  ∃ tickets a end_, fromKey g k = some tickets ∧ run (initial t) xs = some end_ ∧
    (∀ i, how t tickets xs i (a i)) ∧ rows = cells a

theorem reports_iff (ct : t.Closed) : reports Later t g k xs rows ↔ reports At t g k xs rows := by
  simp only [reports,later_iff ct]

/-- Saving positive rows at different instants does not require them to
    coexist. Switching to word-based descendant checks preserves even the
    set of legal scripts and the complete marked tables, for fixed observers,
    reference oracle, local implementation, and bound. -/
theorem specification_iff (other : Reports) (o : Oracle)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound)
    (obs : ReferenceObservation) :
    let R := reader (DescendantWindowSpec.add (reports Later) other)
    let S := reader (DescendantWindowSpec.add (reports At) other)
    (Represents R closedInputs o ∧ MeetsSpec (paired R) o B I phys F obs) ↔
      (Represents S closedInputs o ∧ MeetsSpec (paired S) o B I phys F obs) := by
  have same {t : Term} (ct : t.Closed) : reader (DescendantWindowSpec.add (reports Later) other) t =
      reader (DescendantWindowSpec.add (reports At) other) t := by
    funext r p n xs rows
    simp only [reader,DescendantWindowSpec.add,reports_iff ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun ct => same ct),LampingCheckpointWires.transfer_closed (fun ct => (same ct).symm)⟩

end S8S10.PortOrigin.SocketRowHistory
