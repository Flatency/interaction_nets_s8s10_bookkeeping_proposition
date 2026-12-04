import S8S10.NativeKeyedBetaLeaf
import S8S10.AffineBeta

namespace S8S10.PortOrigin.NativeKeyedReadCursorObstruction
open NativeBalancedFanRead (rawRead rawMove)
open NativeReadCorridorTransfer (Move)

/-- The correct replacement for the ordinary same-sink lemma keeps the
entire stack context fixed. Lexical environments and fuels may differ. -/
theorem same_size_at_cursor {m : Move K}
    (left : NativeBalancedFanRead.decode m k Γ ctx e = some t)
    (right : NativeBalancedFanRead.decode m l Δ ctx e = some u) : t.treeSize = u.treeSize := by
  induction k generalizing l Γ Δ ctx e t u with
  | zero => contradiction
  | succ k ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      obtain ⟨v,next,step⟩ : ∃ v next, m e ctx = (v,next) := ⟨_,_,rfl⟩
      cases v <;> simp only [NativeBalancedFanRead.decode.eq_2,step] at left right
      case stuck => contradiction
      case binder n =>
        split at left <;> try contradiction
        split at right <;> try contradiction
        cases Option.some.inj left
        cases Option.some.inj right
        rfl
      case abstraction n =>
        obtain ⟨b,rd,rfl⟩ := Option.map_eq_some_iff.mp left
        obtain ⟨c,rd',rfl⟩ := Option.map_eq_some_iff.mp right
        exact congrArg (·+1) (ih rd rd')
      case application f a =>
        obtain ⟨f,rf,rest⟩ := Option.bind_eq_some_iff.mp left
        obtain ⟨a,ra,rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨g,rg,rest⟩ := Option.bind_eq_some_iff.mp right
        obtain ⟨b,rb,rfl⟩ := Option.map_eq_some_iff.mp rest
        simp only [Term.treeSize,ih rf rg,ih ra rb]
      case follow q => exact ih left right

/-- The naive keyed analogue of the ordinary freshAt check. -/
def freshAt (m : Move K) : Nat → List Nat → FanContext.Context K → Endpoint → Bool
  | 0,_,_,_ => true
  | k+1,env,ctx,e =>
    let (v,next) := m e ctx
    match v with
    | .abstraction n => !env.contains n && freshAt m k (n :: env) next (.port n 2)
    | .application f a => freshAt m k env next f && freshAt m k env next a
    | .follow q => freshAt m k env next q
    | _ => true

/-- Five-node well-formed rooted residual. The two fans have a test key;
no compiler reachability or retained-producer history is claimed. -/
def net : Net Tag := ⟨[(0,.lam),(1,.lam),(2,.dupPos),(3,.dupNeg),(4,.eraNeg)],
  [(.pin 0,.port 3 1),(.port 3 0,.port 0 0),(.port 0 2,.port 2 0),
   (.port 2 1,.port 3 2),(.port 2 2,.port 1 0),(.port 0 1,.port 4 0),
   (.port 1 1,.port 1 2)]⟩
def key (_ : Nat) (_ : Tag) : Unit := ()
def empty : FanContext.Context Unit := fun _ => []
def stack (b : Bool) : FanContext.Context Unit := fun _ => [b]
def shallow : Term := .lam (.lam (.var 0))
def deep : Term := .lam shallow

theorem well_formed : net.WellFormed nativeSignature [.neg] := by decide +kernel

/-- Same physical sink and same lexical environment, but distinct actual
fan stacks yield distinct tree sizes. This refutes unrestricted same_size. -/
theorem stack_changes_shape :
    rawRead net key 8 [] (stack false) (.port 3 0) = some deep ∧
    rawRead net key 8 [] (stack true) (.port 3 0) = some shallow ∧
    deep.treeSize ≠ shallow.treeSize := by decide +kernel

/-- Even an empty-stack successful root read can enter lambda owner 0
twice. Its binder is unused, so the keyed singleton variable rule does not
reject the repeated frames. Thus root readability alone does not imply
old-style binder freshness. This is not a reachable-compiler counterexample. -/
theorem readable_not_fresh :
    rawRead net key 8 [] empty (.pin 0) = some deep ∧
    freshAt (rawMove net key) 8 [] empty (.pin 0) = false := by decide +kernel

end S8S10.PortOrigin.NativeKeyedReadCursorObstruction
