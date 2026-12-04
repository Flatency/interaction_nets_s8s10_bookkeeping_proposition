import S8S10.FirstForkUnused

namespace S8S10.PortOrigin.CommResidualPorts

open Source (Addr)
open Development (Mark)
open SocketCausality (Tree)
open FrozenSocketOrigins (Origin locate birth)
open GroupedRequestOrigins (Request History)
open VariablePortReference (owner)

abbrev Labels := List (Mark × Mark)

/-- One entry for each dynamic owner and each indicated use of its binder. -/
def entries (owners : List Mark) (uses : List Addr) : Labels :=
  owners.flatMap fun b => uses.map fun x => (⟨x,b.copies⟩,b)

def cell (outer inner : Request) (i j : Bool) : Labels :=
  entries (outer.through i inner.owner).marks (inner.uses.get j)

/-- Inspect an auxiliary of one residual, without reading its partner. -/
def auxiliary (g : Net Tag) (tree : Tree) (side : Bool) : Option Labels := do
  match ← locate g tree with
  | .object (.splitter r) => return entries r.owner.marks (r.uses.get side)
  | .front (.splitter r) n q =>
    guard (n < 2)
    return cell q r side (n == 1)
  | _ => none

/-- The pre-interaction report tests source ownership on all four cells.
    The chosen fan rule does not occur in the query. -/
def candidates (g : Net Tag) (p n : Tree) (i j : Bool) : Option Labels := do
  let o ← locate g p
  let q ← o.request
  let .object (.splitter r) ← locate g n | none
  return cell q r i j

def read (g : Net Tag) (p n : Tree) (s : Development.Marked) (i j : Bool) : Option Labels :=
  (candidates g p n i j).map fun ws => ws.filter fun (x,b) => owner s x == some b

def out (p n : Tree) (slot : Nat) := Tree.output (actionOf .dupPos .dupNeg false) slot p n

private theorem births (input : o.request = some q) (r : Request) (i : Bool) :
    birth (actionOf .dupPos .dupNeg false) i.toNat o (.object (.splitter r)) =
      some (.object (.splitter {r with owner := q.through i r.owner})) ∧
    birth (actionOf .dupPos .dupNeg false) (2+i.toNat) o (.object (.splitter r)) =
      some (.front (.splitter r) i.toNat q) := by
  cases q with | mk caller cut arms =>
    cases arms
    cases i <;> simp only [birth,show ((actionOf .dupPos .dupNeg false).positive == Tag.dupPos) = true from rfl,
      ↓reduceIte,Bool.true_or,input] <;> exact ⟨rfl,rfl⟩

theorem negative (pos : locate g p = some o) (moving : o.request = some q)
    (neg : locate g n = some (.object (.splitter r))) (i : Bool) :
    locate g (out p n i.toNat) = some (.object (.splitter {r with owner := q.through i r.owner})) := by
  simp only [out,locate,pos,neg]; exact (births moving r i).1

theorem positive (pos : locate g p = some o) (moving : o.request = some q)
    (neg : locate g n = some (.object (.splitter r))) (j : Bool) :
    locate g (out p n (2+j.toNat)) = some (.front (.splitter r) j.toNat q) := by
  simp only [out,locate,pos,neg]; exact (births moving r j).2

/-- Includes the wire of the native patch, both independently decoded
    endpoints and their complete ordered list, even for multi-owner forks. -/
theorem wire (pos : locate g p = some o) (moving : o.request = some q)
    (neg : locate g n = some (.object (.splitter r))) (i j : Bool) :
    ((nativeRhs false .dupPos .dupNeg).getD default).HasWire
      (.port i.toNat (1+j.toNat)) (.port (2+j.toNat) (1+i.toNat)) ∧
    auxiliary g (out p n i.toNat) j = some (cell q r i j) ∧
    auxiliary g (out p n (2+j.toNat)) i = some (cell q r i j) := by
  refine ⟨?_,?_,?_⟩
  · cases i <;> cases j <;> decide
  · rw [auxiliary,negative pos moving neg]; rfl
  · rw [auxiliary,positive pos moving neg]; cases j <;> rfl

theorem read_of (pos : locate g p = some o) (moving : o.request = some q)
    (neg : locate g n = some (.object (.splitter r))) :
    read g p n s i j = some ((cell q r i j).filter fun (x,b) => owner s x == some b) := by
  simp [read,candidates,pos,neg,moving]

end S8S10.PortOrigin.CommResidualPorts
