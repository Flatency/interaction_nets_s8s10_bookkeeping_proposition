import S8S10.AmbientCopyObservation

namespace S8S10.PortOrigin.FanReadRegion

open GroupedRequestMachine (Node erase)
open AmbientCopyRead (read record)
open Readback (view mate label)

private def hasRequest (g : Net Node) (n : Nat) :=
  ((record g n).bind GroupedRequestOrigins.Label.request).isSome

/-- Inspect only the ports a root traversal can enter. Crossing a negative
    fan is safe when both readers can push a branch, even with different
    keys. A positive principal would consult those keys and ends the test. -/
def check (g h : Net Node) : Nat → Endpoint → Bool
  | 0,_ => false
  | k+1,e => match view (erase g) e with
    | .binder _ => true
    | .abstraction n => check g h k (.port n 2)
    | .application f x => check g h k f && check g h k x
    | .follow (.port n 0) =>
      if (GroupedStackOrder.keyAt g n).isSome then hasRequest h n && check g h k (.port n 0) else !hasRequest h n
    | .follow _ => true
    | .stuck => match mate (erase g) e with
      | some (.port n 0) => label (erase g) n != some .dupPos
      | _ => true

/-- A successful finite inspection certifies every read depth, including
    failure. The environments share lambda IDs; their branch stacks and
    the lambda histories stored in the two graphs may be unrelated. -/
theorem sound (same : erase g = erase h) (ok : check g h k e = true) (fuel env a b) :
    GroupedStackOrder.keyedRead g fuel env a e = read h fuel env b e := by
  induction k generalizing e fuel env a b with
  | zero => contradiction
  | succ k ih =>
    cases fuel with
    | zero => rfl
    | succ f =>
      cases v : view (erase g) e <;> simp only [check,v] at ok <;>
        simp only [GroupedStackOrder.keyedRead,AmbientCopyRead.read,← same,v]
      case abstraction n =>
        rw [ih ok f (n::env) a b]
        cases read h f (n::env) b (.port n 2) <;> rfl
      case application l r =>
        obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
        rw [ih hl f env a b,ih hr f env a b]
      case follow out =>
        cases out with
        | pin => rfl
        | port n slot =>
          cases slot with
          | succ => rfl
          | zero =>
            cases l : GroupedStackOrder.keyAt g n <;>
              cases r : (record h n).bind GroupedRequestOrigins.Label.request <;>
              simp [hasRequest,l,r] at ok ⊢
            exact ih ok _ _ _ _
      case stuck =>
        cases m : mate (erase g) e with
        | none => rfl
        | some ep =>
          cases ep with
          | pin => rfl
          | port n slot =>
            cases slot with
            | succ => rfl
            | zero =>
              have off : label (erase g) n ≠ some .dupPos := by simpa [m] using ok
              simp [off,guard,failure]

end S8S10.PortOrigin.FanReadRegion
