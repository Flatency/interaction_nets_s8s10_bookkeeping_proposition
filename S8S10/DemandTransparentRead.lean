import S8S10.CompiledInput
import S8S10.DemandPhaseColor
import S8S10.PassiveGraph

namespace S8S10.DemandTransparentRead

private def isDemand : Option Tag → Bool
  | some .frc | some .nfrcNeg | some .nfrcPos => true
  | _ => false

/-- Preserve the ordinary syntax view. At either socket of a unary demand,
    continue from its other socket with the same lexical environment. -/
def view (g : Net Tag) (sink : Endpoint) : Readback.View :=
  match Readback.view g sink with
  | .stuck =>
    match Readback.mate g sink with
    | some (.port n 0) => if isDemand (Readback.label g n) then .follow (.port n 1) else .stuck
    | some (.port n 1) => if isDemand (Readback.label g n) then .follow (.port n 0) else .stuck
    | _ => .stuck
  | layer => layer

def readAt (g : Net Tag) : Nat → List Nat → Endpoint → Option Term
  | 0, _, _ => none
  | k+1, env, sink =>
    match view g sink with
    | .stuck => none
    | .binder n => (env.finIdxOf? n).map fun i => .var i.val
    | .abstraction n => (readAt g k (n :: env) (.port n 2)).map .lam
    | .application fn arg =>
      (readAt g k env fn).bind fun f => (readAt g k env arg).map (.app f)
    | .follow next => readAt g k env next

def ReadsAt (g : Net Tag) (env : List Nat) (sink : Endpoint) (v : Term) : Prop :=
  ∃ k, readAt g k env sink = some v

abbrev ReadsRoot (g : Net Tag) := ReadsAt g [] (.pin 0)

theorem readAt_mono (hit : readAt g k env sink = some v) (le : k ≤ m) :
    readAt g m env sink = some v := by
  induction k generalizing env sink v m with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have smaller := Nat.le_of_succ_le_succ le
    cases h : view g sink <;> simp only [readAt,h] at hit ⊢
    case stuck => contradiction
    case binder => exact hit
    case abstraction =>
      obtain ⟨_,body,rfl⟩ := Option.map_eq_some_iff.mp hit
      simp [ih body smaller]
    case application =>
      obtain ⟨_,fn,tail⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,arg,rfl⟩ := Option.map_eq_some_iff.mp tail
      simp [ih fn smaller,ih arg smaller]
    case follow => exact ih hit smaller

theorem ReadsAt.unique (left : ReadsAt g env sink v) (right : ReadsAt g env sink u) : v = u := by
  obtain ⟨i,h⟩ := left
  obtain ⟨j,k⟩ := right
  exact Option.some.inj ((readAt_mono h (Nat.le_max_left i j)).symm.trans
    (readAt_mono k (Nat.le_max_right i j)))

/-- Demand transparency preserves every successful ordinary read at the original fuel. -/
theorem of_ordinary (hit : Readback.readAt g k env sink = some t) : readAt g k env sink = some t := by
  induction k generalizing env sink t with
  | zero => contradiction
  | succ k ih =>
    cases h : Readback.view g sink <;> simp only [Readback.readAt,h] at hit
    case stuck => contradiction
    case binder => simpa [readAt,view,h] using hit
    case abstraction =>
      obtain ⟨_,body,rfl⟩ := Option.map_eq_some_iff.mp hit
      simp [readAt,view,h,ih body]
    case application =>
      obtain ⟨_,fn,tail⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,arg,rfl⟩ := Option.map_eq_some_iff.mp tail
      simp [readAt,view,h,ih fn,ih arg]
    case follow => simpa [readAt,view,h] using ih hit

theorem root_of_ordinary (hit : S8S10.ReadsRoot g v) : ReadsRoot g v :=
  let ⟨k,ok⟩ := hit
  ⟨k,of_ordinary ok⟩

/-- One additional traversal step crosses the root NFRC of a compiled input. -/
theorem root_of_input (hit : Readback.readInput g k = some t) : readAt g (k+1) [] (.pin 0) = some t := by
  unfold Readback.readInput at hit
  split at hit <;> try contradiction
  rename_i n w
  by_cases tag : Readback.label g n = some .nfrcNeg
  · have body : Readback.readAt g k [] (.port n 0) = some t := by simpa [tag,guard] using hit
    have ordinary : Readback.view g (.pin 0) = .stuck := by simp only [Readback.view,w,tag]; rfl
    simpa [readAt,view,ordinary,w,tag,isDemand] using of_ordinary body
  · simp [tag,guard,failure] at hit

theorem compile_at_bound (A : Placement) (closed : t.Closed) :
    readAt (compileRoot A t) (Readback.fuelBound (compileRoot A t) + 1) [] (.pin 0) = some t :=
  root_of_input (Readback.graphInput_compile A closed)

theorem compile_iff (A : Placement) (closed : t.Closed) (v : Term) :
    ReadsRoot (compileRoot A t) v ↔ t = v := by
  have input : ReadsRoot (compileRoot A t) t := ⟨_,compile_at_bound A closed⟩
  exact ⟨ReadsAt.unique input,fun e => e ▸ input⟩

/-- A passive FRC between a lambda's body and its binder. Its three wires
    and all of its sockets admit the constantly hot coloring. -/
def frcIdentity : Net Tag :=
  ⟨[(0,.lam),(1,.frc)],[(.pin 0,.port 0 0),(.port 0 2,.port 1 1),(.port 1 0,.port 0 1)]⟩

theorem terminal_obstruction :
    frcIdentity.WellFormed nativeSignature [.neg] ∧ DemandPhase.Colored frcIdentity ∧
    NoActivePair nativeSignature frcIdentity ∧ ReadsRoot frcIdentity (.lam (.var 0)) ∧
    (¬ ∃ v, S8S10.ReadsRoot frcIdentity v) := by
  refine ⟨by decide,⟨⟨fun _ => true,fun _ => true,rfl,?_,?_,fun _ _ _ => rfl⟩⟩,?_,⟨3,by decide⟩,?_⟩
  · intro n t live k
    simp [frcIdentity] at live
    rcases live with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
  · intro n t live
    simp [frcIdentity] at live
    rcases live with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [DemandPhase.Allowed]
  · have passive : frcIdentity.wires.all PassiveGraph.passive := by decide
    intro i j a b active
    rcases active.2.2.2.2.2 with w | w <;> exact Bool.noConfusion (List.all_eq_true.mp passive _ w)
  · rintro ⟨v,seen⟩
    have bounded := Readback.readsRoot_iff_bound.mp seen
    have blocked : Readback.readAt frcIdentity (Readback.fuelBound frcIdentity) [] (.pin 0) = none := by decide
    rw [blocked] at bounded
    contradiction

end S8S10.DemandTransparentRead
