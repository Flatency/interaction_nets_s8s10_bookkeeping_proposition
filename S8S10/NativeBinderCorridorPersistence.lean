import S8S10.NativeKeyedBinderLastWrite
import S8S10.NativeKeyedOldSyntaxCopy

/-! A compiler binder corridor cannot have an active negative fan in
its interior. Provided its entry and terminal owner survive, any
native firing preserves the entire corridor and its keyed write. -/
namespace S8S10.PortOrigin.NativeBinderCorridorPersistence
open NativeKeyedBinderLastWrite (Corridor)
open NativeRetainedFanNames (labelKey)
open FanNativeWires (Regular)
open Compiler (BinderReadPath)
open Schedule (Trace)

theorem Corridor.to_binder_path [DecidableEq K] {key : Nat → Tag → K}
    (path : Corridor g key name owner e written) : BinderReadPath g e (.port owner 1) := by
  induction path with
  | direct wire => exact .direct wire
  | @via e n later b wire fan _ ih =>
    refine .via wire ?_ fan ih
    cases b <;> decide

private theorem wire_survives (edge : RefFire o r f s) (wire : r.net.HasWire e z)
    (left : e.away f.positiveId f.negativeId) (right : z.away f.positiveId f.negativeId) :
    s.net.HasWire e z := by
  cases edge
  exact wire.elim (fun mem => .inl (contract_retains_wire mem left right))
    (fun mem => .inr (contract_retains_wire mem right left))

private theorem node_survives (edge : RefFire o r f s) (mem : (i,tag) ∈ r.net.nodes)
    (away : i ≠ f.positiveId ∧ i ≠ f.negativeId) : (i,tag) ∈ s.net.nodes := by
  cases edge
  exact contract_retains_node mem away.1 away.2

/-- The inspected negative fan cannot be either member of the actual
principal-principal firing: a negative label excludes the positive
member, and the remaining binder path excludes a principal mate. -/
theorem interior_away (reg : Regular r.net) (edge : RefFire o r f s)
    (fan : (i,.dupNeg) ∈ r.net.nodes) (tail : BinderReadPath r.net (.port i 0) (.port owner 1)) :
    i ≠ f.positiveId ∧ i ≠ f.negativeId := by
  cases edge with
  | @fire p n a b rhs live patch =>
    constructor
    · intro eq
      change i = p at eq
      subst i
      have same := reg.tag_eq fan live.2.1
      subst a
      cases live.2.2.2.1
    · intro eq
      change i = n at eq
      subst i
      exact NativeKeyedOldSyntaxCopy.binder_not_principal reg tail live.2.2.2.2.2.symm

/-- A proof for the actual read corridor transports the exact key write,
not merely a successful post-state observation. Only the old entrance
and the terminal binder owner have explicit survival assumptions. -/
theorem preserves_step (wf : r.net.WellFormed nativeSignature bd) (edge : RefFire o r f s)
    (path : Corridor r.net (labelKey r) name owner e written)
    (entry : e.away f.positiveId f.negativeId) (binder : owner ≠ f.positiveId ∧ owner ≠ f.negativeId) :
    Corridor s.net (labelKey s) name owner e written := by
  have reg := Regular.of_wellFormed wf
  induction path with
  | direct wire => exact .direct (wire_survives edge wire entry binder)
  | @via endpoint v later b wire node tail ih =>
    have safe := interior_away reg edge node (Corridor.to_binder_path tail)
    have moved := wire_survives edge wire entry safe
    have resident := node_survives edge node safe
    have rest := ih safe
    have new : Corridor s.net (labelKey s) name owner endpoint
        (later.or (if labelKey s v .dupNeg = name then some b else none)) := .via moved resident rest
    rw [NativeRetainedFanNames.labelKey_survives edge node safe.1 safe.2] at new
    exact new

/-- No matter how many arbitrary old physical rules fire outside those
boundary owners, the same ordered requests still write the same bit. -/
theorem preserves_trace (wf : r.net.WellFormed nativeSignature bd)
    (run : Trace (RefFire o) fs r s) (path : Corridor r.net (labelKey r) name owner e written)
    (safe : ∀ f ∈ fs, e.away f.positiveId f.negativeId ∧ owner ≠ f.positiveId ∧ owner ≠ f.negativeId) :
    Corridor s.net (labelKey s) name owner e written := by
  induction run with
  | nil => exact path
  | cons fire rest ih =>
    obtain ⟨entry,binder⟩ := safe _ (.head _)
    exact ih (fire.wellFormed wf) (preserves_step wf fire path entry binder)
      (fun f member => safe f (.tail _ member))

end S8S10.PortOrigin.NativeBinderCorridorPersistence
