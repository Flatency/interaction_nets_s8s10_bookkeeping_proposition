import S8S10.NativeKeyedCopiedOperand
import S8S10.NativeKeyedStackEffects

namespace S8S10.PortOrigin.NativeKeyedTopOperand

open NativeBalancedFanRead (rawMove action)
open NativeKeyedBetaBody (Compatible)
open NativeKeyedCopiedOperand (output layers)
open NativeKeyedStackEffects (PathEdits normalize)
open FanNativeWires (route)

private theorem same_head_iff_take (left right : List Bool) :
    left.head? = right.head? ↔ left.take 1 = right.take 1 := by
  cases left <;> cases right <;> simp

/-- At the actual copied operand, the exact fixed-graph compatibility
condition for every nonzero fuel is equality of one stack head. No
restriction is imposed on the key's tail or on any other key. Empty
heads are compared too: they preserve the same blocked layer, not a
successful read. -/
theorem compatible_iff_head [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (use : g.HasWire e (.port p 1))
    (entry : route .lam p n g.nextId e = some z) :
    Compatible (rawMove (output g p n) key) (fuel+1) left right z ↔
      (left (key (g.nextId+2) .dupPos)).head? = (right (key (g.nextId+2) .dupPos)).head? := by
  obtain ⟨lm,binders⟩ := layers (key := key) wf live use entry left
  have rm := (layers (key := key) wf live use entry right).1
  cases l : left (key (g.nextId+2) .dupPos) with
  | nil =>
    cases r : right (key (g.nextId+2) .dupPos) <;>
      simp [Compatible,lm,rm,action,l,r]
  | cons lb lt =>
    cases r : right (key (g.nextId+2) .dupPos) with
    | nil => simp [Compatible,lm,rm,action,l,r]
    | cons rb rt =>
      have lo c := binders false c
      have hi c := binders true c
      simp only [Bool.false_eq_true,if_false,if_true] at lo hi
      cases lb <;> cases rb <;> cases fuel <;>
        simp [Compatible,lm,rm,action,l,r,lo,hi]

/-- A real body path can pass its stack-head obligation by comparing
the normalized consumed/produced heads at the one actual key, even
if it temporarily consumes and later restores the same selected bit. -/
theorem compatible_of_path [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (use : g.HasWire e (.port p 1))
    (entry : route .lam p n g.nextId e = some z)
    (path : PathEdits (output g p n) key (key (g.nextId+2) .dupPos) left startPoint right endPoint es)
    (effect : normalize es = some summary)
    (preserves : summary.consume.head? = summary.produce.head?) :
    Compatible (rawMove (output g p n) key) (fuel+1) left right z := by
  apply (compatible_iff_head wf live use entry).mpr
  apply (same_head_iff_take _ _).mpr
  obtain ⟨real,tail,norm,before,after⟩ := (NativeKeyedStackEffects.run_iff es _ _).mp path.exact
  have same := Option.some.inj (effect.symm.trans norm)
  subst real
  rw [before,after]
  exact (NativeKeyedStackEffects.uniform_prefix_iff 1 _ _).mpr
    ((same_head_iff_take _ _).mp preserves) tail

end S8S10.PortOrigin.NativeKeyedTopOperand
