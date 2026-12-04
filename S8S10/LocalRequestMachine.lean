import S8S10.LocalRequestChoice
import S8S10.LineageSourceHistory

namespace S8S10.PortOrigin.LocalRequestMachine

abbrev Record := Option Lineage.Label
abbrev Node := Cell Record Empty

instance : DecidableEq Node
  | .core a p, .core b n =>
    if h : a = b ∧ p = n then isTrue (by rcases h with ⟨rfl,rfl⟩; rfl)
    else isFalse (by intro eq; cases eq; exact h ⟨rfl,rfl⟩)
  | .manager _ m, _ => nomatch m
  | _, .manager _ m => nomatch m

/-- Read the two parent records and the wiring of this local patch at a newborn slot. -/
def localNewborn (a b : Tag) (p n : Record) (rhs : Net Tag) (slot : Nat) : Record := do
  if a == .eraPos || b == .eraNeg then none
  else if a == .dupPos || b == .dupNeg then
    let left := a == .dupPos
    let (moving, object, tag) := if left then (p, n, b) else (n, p, a)
    let req ← moving.bind Lineage.Label.request
    Lineage.spreadLabel rhs left tag req object slot
  else if a == .lapp then
    if slot == 0 then p else n
  else if slot == 0 && (a == .lam && (b == .frc || b == .nfrcNeg) || a == .nfrcPos) then
    if a == .lam then p else n
  else none

theorem localNewborn_eq (book : Lineage.Labels) (f : Frame) (rhs : Net Tag) (slot : Nat) :
    localNewborn f.action.positive f.action.negative
      (book.lookup f.positiveId) (book.lookup f.negativeId) rhs slot = Lineage.newborn book f rhs slot := by
  rcases f with ⟨before, pos, neg, ⟨a, b, pairing⟩⟩
  by_cases zero : slot == 0 <;> cases a <;> cases b <;>
    simp [localNewborn, Lineage.newborn, zero] <;> rfl

def decorate (base : Net Tag) (record : Nat → Tag → Record) : Net Node :=
  ⟨base.nodes.map (fun (id, tag) => (id, .core tag (record id tag))), base.wires⟩

theorem decorate_ports (base : Net Tag) (record : Nat → Tag → Record) (boundary : List Polarity) :
    (decorate base record).portList (cellSignature Record Empty) boundary =
      base.portList nativeSignature boundary := by
  simp [Net.portList, decorate, List.flatMap_map, cellSignature, nativeSignature]

theorem decorate_wellFormed (base : Net Tag) (record : Nat → Tag → Record) (boundary : List Polarity) :
    (decorate base record).wellFormedB (cellSignature Record Empty) boundary =
      base.wellFormedB nativeSignature boundary := by
  simp only [Net.wellFormedB, Net.polarized, decorate_ports]
  simp [decorate, List.map_map, Function.comp_def]

theorem decorate_valid {a b : Tag} {same : Bool} {rhs : Net Tag}
    (valid : nativeRhs same a b = some rhs) (p n : Record) (labels : Nat → Tag → Record) :
    ValidRHS (cellSignature Record Empty) (.core a p) (.core b n) (decorate rhs labels) := by
  change (decorate rhs labels).wellFormedB _ (rhsBoundary nativeSignature a b) = true
  rw [decorate_wellFormed]
  exact nativeRhs_valid a b same rhs valid

def decision (a b : Tag) (p n : Record) : Option Bool :=
  if a == .dupPos && b == .dupNeg then LocalRequestChoice.choose p n else some false

def rule : Node → Node → Option (S8S10.Patch Record Empty)
  | .core a p, .core b n => do
    let same ← decision a b p n
    let rhs ← nativeRhs same a b
    return ⟨decorate rhs (fun slot _ => localNewborn a b p n rhs slot), some (actionOf a b same)⟩
  | .manager _ m, _ => nomatch m
  | _, .manager _ m => nomatch m

def machine : Machine Record Empty where
  rule := rule
  typed := by
    rintro (⟨a,p⟩ | ⟨_,m⟩) (⟨b,n⟩ | ⟨_,m⟩) k fired <;> try exact nomatch m
    obtain ⟨same, _, produced⟩ := Option.bind_eq_some_iff.mp fired
    obtain ⟨rhs, selected, eq⟩ := Option.bind_eq_some_iff.mp produced
    cases eq
    exact decorate_valid selected p n _

def init (I : Lineage.Input) : Net Node :=
  decorate I.net (fun id _ => (Lineage.inputLabels I).lookup id)

theorem init_decoration (I : Lineage.Input) : EdgeDecoration I.net (init I) :=
  .core (fun id _ => (Lineage.inputLabels I).lookup id)

theorem init_wellFormed (I : Lineage.Input) (h : I.net.WellFormed nativeSignature boundary) :
    (init I).WellFormed (cellSignature Record Empty) boundary := by
  unfold init Net.WellFormed
  rw [decorate_wellFormed]
  exact h

theorem no_managers (I : Lineage.Input) :
    managerCount (init I) = 0 ∧ ∀ {g c h}, Fire machine g c h → c.managers = 0 :=
  ⟨noManagers _, by intro g c h step; cases step; exact noManagers _⟩

end S8S10.PortOrigin.LocalRequestMachine
