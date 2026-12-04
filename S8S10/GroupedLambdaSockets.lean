import S8S10.SocketRowLamping
import S8S10.FrozenRequestBinding

namespace S8S10.PortOrigin.GroupedLambdaSockets

open Source (Addr usesOf binderAt)
open Development (Mark Marked)
open FiniteSourceHistory (initial run addresses)
open LambdaSocketRows (Row Answer leaves scope now)
open RepeatedLocalHistory (subtree)
open ProducerBindingTransport (Key)

/-- Read the same native producer regardless of group size. A child split
    narrows an inherited interval via Request.through before enumerating marks. -/
abbrev Axis := Branches (List Mark)
structure Sockets where
  positive : Axis
  negative : Axis
  deriving DecidableEq, Repr

def front (g : Net Tag) (tree : SocketCausality.Tree) (aux : Nat) : Option Axis := do
  let .front (.node .lam h) output q ← FrozenSocketOrigins.locate g tree | none
  guard (output == aux)
  return ⟨(q.through false h).marks,(q.through true h).marks⟩

def fromKey (g : Net Tag) (k : Key) : Option Sockets := do
  return ⟨← front g k.1 0,← front g k.2 1⟩

/-- Among the uses of this input binder, exactly the named site occurs
    in the copy word. Repetition of that site in the word is allowed. -/
def fork (t : Term) (use : Addr) (trail : List Addr) : Bool :=
  (binderAt t use).any fun b => (usesOf t b).filter (fun p => p ∈ trail) == [use]

theorem fork_iff : fork t use trail = true ↔
    ∃ b, binderAt t use = some b ∧ (usesOf t b).filter (fun p => p ∈ trail) = [use] := by
  cases eq : binderAt t use <;> simp [fork,eq]

theorem binary (bound : binderAt t use = some b) (two : usesOf t b = [l,r]) :
    fork t use trail = LambdaSocketRows.fork t use trail := by
  by_cases lh : l ∈ trail <;> by_cases rh : r ∈ trail <;>
    simp [fork,LambdaSocketRows.fork,bound,two,lh,rh] <;> exact BEq.comm ..

def accepts (t : Term) (wanted actual : Mark) :=
  wanted.origin == actual.origin && wanted.copies.all (fun use => fork t use actual.copies)

def shells (t : Term) (s : Marked) (wanted : Mark) (region : Addr) :=
  (addresses s).filterMap fun a => do
    guard (region.isPrefixOf a)
    let .lam m body ← subtree s a | none
    guard (accepts t wanted m)
    return (a,m,body)

abbrev Shell := Addr × Mark × Marked
def unique (t : Term) (s : Marked) (wanted : Mark) (region : Addr) : Option Shell := do
  let [one] := shells t s wanted region | none
  return one

/-- Every ticket in the group must have its own source witness. Failing to
    find a body on one ticket fails the whole observation. -/
def columns (t : Term) (s : Marked) (pos : Mark) (a : Addr) (neg : List Mark) : Option (List (Addr × Mark)) := do
  let out ← neg.mapM (fun ticket => unique t s ticket (scope pos ticket a))
  return out.flatMap (fun sh => leaves [.body] sh.2.2)

def piece (t : Term) (s : Marked) (neg : Axis) (pos : Mark) : Option Row := do
  let (a,b,_) ← unique t s pos []
  return ⟨b,⟨← columns t s pos a neg.first,← columns t s pos a neg.second⟩⟩

def locate (t : Term) (s : Marked) (tickets : Sockets) (i : Bool) : Option (List Row) := do
  let pos := tickets.positive.get i
  guard (!pos.isEmpty && !tickets.negative.first.isEmpty && !tickets.negative.second.isEmpty)
  pos.mapM (piece t s tickets.negative)

def read (rows : List Row) (s : Marked) := rows.mapM (now · s)

def cells (answers : Bool → List Answer) : FanJointWitness.Cells :=
  fun i j => some ((answers i).flatMap (fun a => LambdaSocketRows.marks a j))

def At (t : Term) (k : Sockets) (xs : List Addr) (i : Bool) (a : List Answer) : Prop :=
  ∃ pre rest s rows, xs = pre ++ rest ∧ run (initial t) pre = some s ∧
    locate t s k i = some rows ∧ read rows s = some a

abbrev Observation := Term → Sockets → List Addr → Bool → List Answer → Prop

def reports (how : Observation) : SourceReportSchedules.Reports := fun t g k xs wires =>
  ∃ tickets a end_, fromKey g k = some tickets ∧ run (initial t) xs = some end_ ∧
    (∀ i, how t tickets xs i (a i)) ∧ wires = cells a

end S8S10.PortOrigin.GroupedLambdaSockets
