import S8S10.DemandPhaseFire
import S8S10.ContractInventory

namespace S8S10.AffinePotential

open DemandPhase

/-- Heating a cold ordinary cell pays for both outgoing normal-form demands.
    Rotating a frozen application also releases credit. -/
def weight (t : Tag) (hot : Bool) : Nat :=
  match t with
  | .nfrcPos | .nfrcNeg | .eraPos | .eraNeg => 1
  | .lapp => 6
  | _ => if hot then 2 else 4

def total (phase : Nat → Bool) (nodes : List (Nat × Tag)) : Nat :=
  (nodes.map fun (n,t) => weight t (phase n)).sum

def potential {g : Net Tag} (c : Coloring g) : Nat := total c.nodePhase g.nodes

theorem potential_le {g : Net Tag} (c : Coloring g) : potential c ≤ 6 * g.nodes.length := by
  have bound (nodes : List (Nat × Tag)) : total c.nodePhase nodes ≤ 6 * nodes.length := by
    induction nodes with
    | nil => exact Nat.le_refl 0
    | cons node tail ih =>
      obtain ⟨n,t⟩ := node
      have cell : weight t (c.nodePhase n) ≤ 6 := by cases t <;> cases c.nodePhase n <;> decide
      change weight t (c.nodePhase n) + total c.nodePhase tail ≤ 6 * (tail.length+1)
      omega
  exact bound _

/-- Only a fan copying syntax or two fans commuting require outside credit. -/
def copiesSyntaxOrComm (action : Action) : Bool :=
  (action.positive == .dupPos && (action.negative == .app || action.negative == .frc)) ||
  ((action.positive == .lam || action.positive == .lapp) && action.negative == .dupNeg) ||
  (action.positive == .dupPos && action.negative == .dupNeg && action.pairing == some false)

def fanCharge (action : Action) : Nat := if copiesSyntaxOrComm action then 11 else 0

theorem fanCharge_le (action : Action) : fanCharge action ≤ 11 := by
  unfold fanCharge
  split <;> decide

theorem fanCharge_zero (h₁ : action.positive ≠ .dupPos) (h₂ : action.negative ≠ .dupNeg) :
    fanCharge action = 0 := by simp [fanCharge,copiesSyntaxOrComm,h₁,h₂]

private def budget (bit : Bool) (a b : Tag) (ca cb : Bool) (rhs : Net Tag) (mask : Nat) : Bool :=
  valid a b ca cb rhs mask &&
    decide (total mask.testBit rhs.nodes + 1 ≤ weight a ca + weight b cb + fanCharge (actionOf a b bit))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem table_budget : ∀ (bit : Bool) (a b : Tag) (ca cb : Bool),
    ((a != .lapp || !ca) && (b != .lapp || !cb) && (portPhase a ca 0 == portPhase b cb 0)) →
    (nativeRhs bit a b).all (fun rhs => (List.range 16).any (budget bit a b ca cb rhs)) := by
  intro bit a b
  cases a <;> cases b <;> cases bit <;> decide +kernel

private theorem contract_charge (live : ActiveAt nativeSignature g i j a b)
    (rule : nativeRhs bit a b = some rhs) (c : Coloring g)
    (ids : (g.nodes.map Prod.fst).Nodup) (slots : ReachableSlots.Declared g) :
    ∃ d : Coloring (contract nativeSignature g i j a b rhs),
      potential d + 1 ≤ potential c + fanCharge (actionOf a b bit) := by
  let ca := c.nodePhase i
  let cb := c.nodePhase j
  have ok {t h} (p : Allowed t h) : (t != .lapp || !h) = true := by
    by_cases eq : t = .lapp
    · simp [eq,p eq]
    · simp [eq]
  have tab := table_budget bit a b ca cb (by
    simp [ca,cb,ok (c.allowed _ _ live.2.1),ok (c.allowed _ _ live.2.2.1),aligned live c])
  rw [rule] at tab
  obtain ⟨mask,_,yes⟩ := List.any_eq_true.mp tab
  simp only [budget,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨good,localCost⟩ := yes
  let p := colorOfValid good
  obtain ⟨d,kept,born⟩ := extendPatch live c p ids slots
  let residents := ContractInventory.residents i j g
  have prior := (ContractInventory.ordered ids live).map (fun (n,t) => weight t (c.nodePhase n))
  have priorSum : potential c = weight a ca + (weight b cb + total c.nodePhase residents) :=
    prior.sum_nat
  have keepMap : residents.map (fun (n,t) => weight t (d.nodePhase n)) =
      residents.map (fun (n,t) => weight t (c.nodePhase n)) := by
    apply List.map_congr_left
    rintro ⟨n,t⟩ member
    exact congrArg (weight t) (kept _ _ (List.mem_filter.mp member).1)
  have freshMap : (rhs.nodes.map fun (n,t) => (g.nextId + n,t)).map
      (fun (n,t) => weight t (d.nodePhase n)) =
      rhs.nodes.map (fun (n,t) => weight t (mask.testBit n)) := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨n,t⟩ _
    change weight t (d.nodePhase (g.nextId+n)) = _
    rw [born]
    rfl
  have afterSum : potential d = total c.nodePhase residents + total mask.testBit rhs.nodes := by
    change ((residents ++ (rhs.nodes.map fun (node : Nat × Tag) => (g.nextId+node.1,node.2))).map
      (fun (n,t) => weight t (d.nodePhase n))).sum = _
    rw [List.map_append,List.sum_append_nat,keepMap,freshMap]
    rfl
  refine ⟨d,?_⟩
  rw [priorSum,afterSum]
  omega

/-- Every reference step spends one unit. Fan participation can add bounded
    credit, regardless of the history-dependent choice of rule. -/
theorem fire_charge (step : RefFire o r f u) (c : Coloring r.net)
    (ids : (r.net.nodes.map Prod.fst).Nodup) (slots : ReachableSlots.Declared r.net) :
    ∃ d : Coloring u.net, potential d + 1 ≤ potential c + fanCharge f.action := by
  cases step with
  | fire live rule => exact contract_charge live rule c ids slots

/-- In the fan-free fragment, the decrease covers every firing order,
    including erasure, demand propagation and frozen applications. -/
theorem fire (step : RefFire o r f u) (c : Coloring r.net)
    (ids : (r.net.nodes.map Prod.fst).Nodup) (slots : ReachableSlots.Declared r.net)
    (noFans : ∀ i t, (i,t) ∈ r.net.nodes → t ≠ .dupPos ∧ t ≠ .dupNeg) :
    ∃ d : Coloring u.net, potential d < potential c := by
  obtain ⟨d,less⟩ := fire_charge step c ids slots
  have zero : fanCharge f.action = 0 := by
    cases step with
    | fire live _ =>
      exact fanCharge_zero (noFans _ _ live.2.1).1 (noFans _ _ live.2.2.1).2
  exact ⟨d,by omega⟩

end S8S10.AffinePotential
