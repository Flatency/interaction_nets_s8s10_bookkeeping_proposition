import S8S10.Native
import S8S10.Isomorphism
import S8S10.Schedule

namespace S8S10

/-- A native event includes the ANN/COMM decision exactly at the fan/fan interaction. -/
structure Action where
  positive : Tag
  negative : Tag
  pairing : Option Bool
  deriving DecidableEq, Repr

def actionOf (a b : Tag) (same : Bool) : Action :=
  ⟨a, b, if a == .dupPos && b == .dupNeg then some same else none⟩

structure Frame where
  before : Net Tag
  positiveId : Nat
  negativeId : Nat
  action : Action

/-- Histories are proof-side input. The charged local machine cannot query them. -/
structure RefState where
  net : Net Tag
  past : List Frame := []

abbrev Oracle := RefState → Nat → Nat → Bool

def frameOf (o : Oracle) (r : RefState) (i j : Nat) (a b : Tag) : Frame :=
  ⟨r.net, i, j, actionOf a b (o r i j)⟩

inductive RefFire (oracle : Oracle) : RefState → Frame → RefState → Prop where
  | fire {r i j a b rhs} (enabled : ActiveAt nativeSignature r.net i j a b)
      (patch : nativeRhs (oracle r i j) a b = some rhs) :
      RefFire oracle r (frameOf oracle r i j a b)
        ⟨contract nativeSignature r.net i j a b rhs, frameOf oracle r i j a b :: r.past⟩

abbrev RefStep (o : Oracle) := Schedule.Unlabelled (RefFire o)

def NoActivePair (sig : Signature α) (g : Net α) : Prop :=
  ∀ i j a b, ¬ ActiveAt sig g i j a b

theorem ref_terminal_iff (o : Oracle) (r : RefState) :
    Schedule.Terminal (RefStep o) r ↔ NoActivePair nativeSignature r.net := by
  constructor
  · intro halt i j a b atPair
    have has := nativeRhs_total a b atPair.2.2.2.1 atPair.2.2.2.2.1 (o r i j)
    cases h : nativeRhs (o r i j) a b with
    | none => simp [h] at has
    | some rhs => exact halt _ ⟨_, RefFire.fire atPair h⟩
  · rintro clear _ ⟨_, edge⟩
    cases edge with
    | fire enabled _ => exact clear _ _ _ _ enabled

/-- A manager can sit on an edge in either orientation. Records are attached to cells. -/
inductive Cell (Record Manager : Type) where
  | core (tag : Tag) (record : Record)
  | manager (orientation : Polarity) (data : Manager)

def cellSignature (R M : Type) : Signature (Cell R M) where
  principal
    | .core a _ => a.principal
    | .manager s _ => s
  aux
    | .core a _ => a.aux
    | .manager s _ => [s.flip]

def managerCount (g : Net (Cell R M)) : Nat := g.nodes.countP fun (_, a) =>
  match a with | .core .. => false | .manager .. => true

def subdivide (g : Net (Cell R M)) (x y : Endpoint) (pre post : List Wire)
    (i : Nat) (s : Polarity) (m : M) (reverse : Bool) : Net (Cell R M) :=
  let ends := if reverse then (1,0) else (0,1)
  ⟨(i,.manager s m) :: g.nodes, pre ++ [(x,.port i ends.1), (.port i ends.2,y)] ++ post⟩

/-- Initial compilation may label native nodes and subdivide their wires. No native
    combinator is replaced by an evaluator. An insertion must also be well-polarized. -/
inductive EdgeDecoration {R M : Type} (base : Net Tag) : Net (Cell R M) → Prop where
  | core (label : Nat → Tag → R) : EdgeDecoration base
      ⟨base.nodes.map (fun (i,a) => (i, .core a (label i a))), base.wires⟩
  | insert {g : Net (Cell R M)} (old : EdgeDecoration base g) (x y : Endpoint)
      (pre post : List Wire) (cut : g.wires = pre ++ (x,y) :: post)
      (i : Nat) (fresh : ∀ a, (i,a) ∉ g.nodes) (s : Polarity) (m : M) (reverse : Bool)
      (typed : (subdivide g x y pre post i s m reverse).WellFormed (cellSignature R M) [.neg]) :
      EdgeDecoration base (subdivide g x y pre post i s m reverse)

/-- At most one logical commit per physical interaction. Internal protocol steps stutter.
    The local table has no graph, node address, scheduler, or history argument. -/
structure Patch (R M : Type) where
  rhs : Net (Cell R M)
  commit : Option Action

structure Machine (R M : Type) where
  rule : Cell R M → Cell R M → Option (Patch R M)
  typed : ∀ a b k, rule a b = some k → ValidRHS (cellSignature R M) a b k.rhs

/-- A separating pair of reachable local views rules out an immediate fan decision by
    this table. This does not rule out an edge protocol that brings in further information. -/
theorem incompatible_immediate_pairing (B : Machine R M) (a b : Cell R M) :
    ¬ ((∃ p, B.rule a b = some p ∧ p.commit = some (actionOf .dupPos .dupNeg true)) ∧
       (∃ q, B.rule a b = some q ∧ q.commit = some (actionOf .dupPos .dupNeg false))) := by
  rintro ⟨⟨p,hp,ann⟩,⟨q,hq,comm⟩⟩
  cases Option.some.inj (hp.symm.trans hq)
  exact Bool.noConfusion (Option.some.inj (congrArg Action.pairing (Option.some.inj (ann.symm.trans comm))))

structure Charge where
  commit : Option Action
  managers : Nat
  deriving Repr, DecidableEq

inductive Fire (B : Machine R M) : Graph (Cell R M) → Charge → Graph (Cell R M) → Prop where
  | fire {g i j a b patch} (enabled : ActiveAt (cellSignature R M) g i j a b)
      (choice : B.rule a b = some patch) :
      Fire B (graphOf g) ⟨patch.commit, managerCount patch.rhs⟩
        (graphOf (contract (cellSignature R M) g i j a b patch.rhs))

abbrev PhysStep (B : Machine R M) := Schedule.Unlabelled (Fire B)

theorem Fire.input_active {B : Machine R M} (step : Fire B g c h) :
    ∃ raw, graphOf raw = g ∧ ∃ i j a b, ActiveAt (cellSignature R M) raw i j a b := by
  cases step with
  | fire enabled _ => exact ⟨_, rfl, _, _, _, _, enabled⟩

namespace Cost

def ofRun (initialManagers steps bornManagers : Nat) := initialManagers + steps + bornManagers
def work (initialManagers : Nat) (events : List Charge) : Nat :=
  ofRun initialManagers events.length ((events.map Charge.managers).sum)
abbrev Bound := Nat → Nat → Nat
def linear (c : Nat) : Bound := fun n u => c * (1+n+u)

theorem charge_transient (initial : Nat) (event : Charge) (tail : List Charge) :
    work initial (event :: tail) = 1 + event.managers + work initial tail := by
  simp [work, ofRun]; omega

end Cost

/-- The stricter class forbids even a temporary manager creation. Native-cell records remain legal. -/
theorem noManagers (g : Net (Cell R Empty)) : managerCount g = 0 := by
  rcases g with ⟨nodes, wires⟩
  unfold managerCount
  induction nodes with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨i, c⟩ := n
    cases c with
    | core => simpa [List.countP_cons] using ih
    | manager _ x => exact nomatch x

theorem zeroManager_trace_cost {B : Machine R Empty} (init : Net (Cell R Empty))
    {g h : Graph (Cell R Empty)} (path : Schedule.Trace (Fire B) events g h) :
    Cost.work (managerCount init) events = events.length := by
  rw [noManagers]
  induction path with
  | nil => rfl
  | cons step _ ih =>
    cases step with
    | fire => simp [Cost.charge_transient, noManagers, ih, Nat.add_comm]

end S8S10
