import S8S10.IdentityOperandCells
import S8S10.SocketCausality

namespace S8S10.PortOrigin.LambdaFrontBinding

open Development (Mark Marked)
open SocketCausality (Tree groups)

/-- A lambda front names its source lambda and the auxiliary which produced
    it. Both come from the actual spread, before the current fan/fan action. -/
def lambda (tree : Tree) (aux : Nat) : Option Source.Addr := do
  let .output a slot (.input (.lambda path)) _ := tree | none
  guard (a.positive == .lam && a.negative == .dupNeg)
  let (_,port,_) ← PropagatedSocket.frontLayout a slot
  guard (port == aux)
  return path

/-- Lexical wires crossing one saved snapshot, with branch evidence on the
    binder and variable independently. Optional use names refine a copied
    variable to the subfamily that passed through the specified output. -/
def wires (s : Marked) (owner leaf : Source.Addr) (owners leaves : List Source.Addr)
    (context : List Source.Addr) : List (Mark × Mark) :=
  (FiniteSourceHistory.addresses s).filterMap fun v => do
    let (x,b) ← IdentityOperandCells.wire s v
    guard (b.origin == owner && x.origin == leaf && owners.any b.copies.contains &&
      leaves.any x.copies.contains && context.all x.copies.contains)
    return (x,b)

theorem lexical (h : z ∈ wires s owner leaf owners leaves context) :
    ∃ v b, Source.binderAt s.erase v = some b ∧ RepeatedSource.markAt s v = some z.1 ∧
      RepeatedSource.markAt s b = some z.2 ∧ z.2.origin = owner ∧ z.1.origin = leaf ∧
      (∃ a ∈ owners, a ∈ z.2.copies) ∧ (∃ a ∈ leaves, a ∈ z.1.copies) ∧
      ∀ a ∈ context, a ∈ z.1.copies := by
  obtain ⟨v,_,out⟩ := List.mem_filterMap.mp h
  obtain ⟨⟨x,y⟩,wire,out⟩ := Option.bind_eq_some_iff.mp out
  simp only [guard] at out
  split at out <;> try contradiction
  cases out
  obtain ⟨b,bound,vm,bm⟩ := IdentityOperandCells.wire_iff.mp wire
  exact ⟨v,b,bound,vm,bm,by simpa [and_assoc] using (by assumption :
    (y.origin == owner && x.origin == leaf && owners.any y.copies.contains &&
      leaves.any x.copies.contains && context.all x.copies.contains) = true)⟩

structure Query where
  owner : Source.Addr
  leaf : Source.Addr
  owners : List Source.Addr
  leaves : List Source.Addr
  context : List Source.Addr

abbrev Layout := Net Tag → Tree × Tree → Bool → Bool → Option Query

def directPorts : Layout := fun g pair i j => do
  let owner ← lambda pair.1 0
  let body ← lambda pair.2 1
  return ⟨owner,body ++ [.body],← groups g pair.1 i,← groups g pair.2 j,[]⟩

/-- The newborn positive principal is attached to an auxiliary of the
    previous negative lambda-body front. Read the use group on that socket.
    The opposing body front must trace back to the original binder lambda. -/
def residualPorts : Layout := fun g pair i j => do
  let .output a slot pos neg := pair.1 | none
  guard (a == actionOf .dupPos .dupNeg false)
  let rhs ← nativeRhs false .dupPos .dupNeg
  let .pin old ← Readback.mate rhs (.port slot 0) | none
  guard (old == 2 || old == 3)
  let owner ← lambda pos 0
  let body ← lambda neg 1
  guard ((← lambda pair.2 1) == owner)
  let [use] ← groups g neg (old == 3) | none
  return ⟨owner,body ++ [.body],← groups g pair.1 i,← groups g pair.2 j,[use]⟩

def scan (layout : Layout) (g : Net Tag) (s : Marked) (pair : Tree × Tree) : FanJointWitness.Cells := fun i j =>
  (layout g pair i j).map fun q => wires s q.owner q.leaf q.owners q.leaves q.context

abbrev direct := scan directPorts
abbrev afterComm := scan residualPorts

end S8S10.PortOrigin.LambdaFrontBinding
