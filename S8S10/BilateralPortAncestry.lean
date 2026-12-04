import S8S10.BilateralPortGeometry
import S8S10.NativeResidualRequests

namespace S8S10.PortOrigin.BilateralPortAncestry

open SourceForkRequests (Request lookup)
open ResidualRequests (Descriptor)
open BilateralPortGeometry (comm)
open SoleFanAncestry (Fan)

/-- Syntax and administrative partners of a single moving fan contribute
    its actual interaction and slot. Each COMM contributes both previous
    fan ancestries. Leaves name original compiler partitions. -/
inductive Origin where
  | fork (q : Request)
  | spread (a : Action) (slot : Nat) (moving : Origin)
  | grid (row : Bool) (side : Bool) (pos neg : Origin)
  deriving Repr, DecidableEq

def Origin.descriptor : Origin → Descriptor
  | .fork q => .initial q
  | .spread _ _ m => m.descriptor.asFront
  | .grid true i p n => p.descriptor.copied n.descriptor i
  | .grid false _ p _ => p.descriptor.asFront

def Origin.leaves : Origin → List Request
  | .fork q => [q]
  | .spread _ _ m => m.leaves
  | .grid _ _ p n => p.leaves ++ n.leaves

def grid (p n : Origin) : Nat → Option Origin
  | 0 => some (.grid true false p n)
  | 1 => some (.grid true true p n)
  | 2 => some (.grid false false p n)
  | 3 => some (.grid false true p n)
  | _ => none

/-- The fold needs only the original fork lookup and the native log. Its
    calls never require names for administration or passive syntax. -/
def origin (base : Nat → Option Request) : List Frame → Nat → Option Origin
  | [],id => (base id).map Origin.fork
  | f :: fs,id =>
    if id < f.before.nextId then
      if id = f.positiveId ∨ id = f.negativeId then none else origin base fs id
    else
      let slot := id - f.before.nextId
      match f.action.pairing with
      | some true => none
      | some false => do grid (← origin base fs f.positiveId) (← origin base fs f.negativeId) slot
      | none =>
        if f.action.positive = .dupPos then (origin base fs f.positiveId).map (.spread f.action slot)
        else if f.action.negative = .dupNeg then (origin base fs f.negativeId).map (.spread f.action slot)
        else none

private theorem grid_eq (p n : Origin) (s : Nat) :
    (grid p n s).map Origin.descriptor = ResidualRequests.born p.descriptor n.descriptor s := by
  rcases s with _ | (_ | (_ | (_ | s))) <;> rfl

/-- Forgetting the intermediate patch slots and the unused parent gives
    the existing residual request exactly, including unsuccessful lookups. -/
theorem project (base : Nat → Option Request) (fs : List Frame) (id : Nat) :
    (origin base fs id).map Origin.descriptor = ResidualRequests.history base fs id := by
  induction fs generalizing id with
  | nil => cases h : base id <;> simp [origin,ResidualRequests.history,h,Origin.descriptor]
  | cons f fs ih =>
    simp only [origin,ResidualRequests.history,ResidualRequests.advance]
    split
    · split <;> first | rfl | exact ih id
    · rw [← ih f.positiveId,← ih f.negativeId]
      cases f.action.pairing with
      | none =>
        by_cases hp : f.action.positive = .dupPos <;> by_cases hn : f.action.negative = .dupNeg <;>
          cases origin base fs f.positiveId <;> cases origin base fs f.negativeId <;>
          simp [hp,hn,Origin.descriptor]
      | some b =>
        cases b <;> cases origin base fs f.positiveId <;> cases origin base fs f.negativeId <;>
          first | rfl | exact grid_eq ..

theorem original {id : Nat} (found : origin base fs id = some x) :
    ∀ q ∈ x.leaves, ∃ j, base j = some q := by
  induction fs generalizing id x with
  | nil =>
    obtain ⟨q,h,rfl⟩ := Option.map_eq_some_iff.mp found
    exact fun v mem => ⟨id,List.mem_singleton.mp mem ▸ h⟩
  | cons f fs ih =>
    simp only [origin] at found
    split at found
    · split at found <;> first | contradiction | exact ih found
    · cases e : f.action.pairing with
      | none =>
        simp only [e] at found
        split at found
        · obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp found
          exact fun q mem => ih h q mem
        · split at found
          · obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp found
            exact fun q mem => ih h q mem
          · contradiction
      | some b =>
        simp only [e] at found
        cases b with
        | true => contradiction
        | false =>
          obtain ⟨p,lp,tail⟩ := Option.bind_eq_some_iff.mp found
          obtain ⟨n,ln,last_⟩ := Option.bind_eq_some_iff.mp tail
          have both : ∀ q ∈ p.leaves ++ n.leaves, ∃ j, base j = some q :=
            fun q mem => (List.mem_append.mp mem).elim (ih lp q) (ih ln q)
          generalize id-f.before.nextId = slot at last_
          rcases slot with _ | (_ | (_ | (_ | slot))) <;> cases last_ <;> exact both

/-- The same construction applies under every oracle and at every
    placement. No source script, pair answer or producer key is assumed. -/
theorem live {id : Nat} (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (node : (id,tag) ∈ r.net.nodes) (fan : Fan tag) :
    ∃ x, origin (lookup A t) r.past id = some x ∧ ResidualRequests.requestAt r id = some x.descriptor ∧
      ∀ q ∈ x.leaves, (∃ j, lookup A t j = some q) ∧ SourceForkRequests.Truth t q := by
  obtain ⟨d,h,_,_⟩ := NativeResidualRequests.live_fan ct pre node fan
  have mapped := project (lookup A t) r.past id
  rw [← NativeResidualRequests.requestAt_history ct pre,h] at mapped
  obtain ⟨x,hit,rfl⟩ := Option.map_eq_some_iff.mp mapped
  refine ⟨x,hit,h,fun q mem => ?_⟩
  obtain ⟨j,src⟩ := original hit q mem
  exact ⟨⟨j,src⟩,SourceForkRequests.truth src⟩

/-- In the actual successor both rows and both columns contain the same
    two recovered parents. At arm (i,j) the row's auxiliary j is wired
    to the column's auxiliary i. Neither parent's source is a premise. -/
theorem offspring (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (step : RefFire o r f u) (picked : f.action.pairing = some false) :
    ∃ p n, origin (lookup A t) r.past f.positiveId = some p ∧
      origin (lookup A t) r.past f.negativeId = some n ∧
      (∀ q ∈ p.leaves ++ n.leaves, ∃ j, lookup A t j = some q ∧ SourceForkRequests.Truth t q) ∧
      ∀ i j : Bool,
        origin (lookup A t) u.past (f.before.nextId+i.toNat) = some (.grid true i p n) ∧
        origin (lookup A t) u.past (f.before.nextId+(2+j.toNat)) = some (.grid false j p n) ∧
        u.net.HasWire (.port (f.before.nextId+i.toNat) (1+j.toNat))
          (.port (f.before.nextId+(2+j.toNat)) (1+i.toNat)) := by
  cases step with
  | @fire a b pos neg rhs active selected =>
    change (if pos == .dupPos && neg == .dupNeg then some (o r a b) else none) = some false at picked
    split at picked <;> try contradiction
    obtain ⟨rfl,rfl⟩ := (Bool.and_eq_true_iff.mp (by assumption)).imp beq_iff_eq.mp beq_iff_eq.mp
    have choice := Option.some.inj picked
    obtain ⟨p,hp,_,lp⟩ := live ct pre active.2.1 (.inl rfl)
    obtain ⟨n,hn,_,ln⟩ := live ct pre active.2.2.1 (.inr rfl)
    refine ⟨p,n,hp,hn,?_,?_⟩
    · intro q mem
      obtain ⟨⟨j,found⟩,ok⟩ := (List.mem_append.mp mem).elim (lp q) (ln q)
      exact ⟨j,found,ok⟩
    · intro i j
      have newborn (s : Nat) : ¬r.net.nextId+s < r.net.nextId := by omega
      rw [choice] at selected
      cases Option.some.inj selected
      refine ⟨?_,?_,?_⟩
      · simp only [frameOf,origin,newborn,actionOf,beq_self_eq_true,Bool.and_self,if_true,
          choice,hp,hn,Nat.add_sub_cancel_left]
        cases i <;> rfl
      · simp only [frameOf,origin,newborn,actionOf,beq_self_eq_true,Bool.and_self,if_true,
          choice,hp,hn,Nat.add_sub_cancel_left]
        cases j <;> rfl
      · apply contract_internal_wire
        cases i <;> cases j <;> decide

end S8S10.PortOrigin.BilateralPortAncestry

