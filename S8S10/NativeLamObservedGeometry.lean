import S8S10.NativeLamNonfrontPath
import S8S10.PassiveReadNormal

namespace S8S10.PortOrigin.NativeLamObservedGeometry

open NativeBalancedFanRead (rawMove action)
open NativeOrdinaryComponentRead (classify)
open NativeLamNonfrontPath (Child)
open FanContext (Context)

/-- Every owner and recursive endpoint exposed by a node action belongs to
that very physical node. -/
def Local (n : Nat) : Readback.View → Prop
  | .stuck => True
  | .binder owner | .abstraction owner => owner = n
  | .application fn arg => ∃ f a, fn = .port n f ∧ arg = .port n a
  | .follow e => ∃ slot, e = .port n slot

variable [DecidableEq K]

theorem action_local (entry : Option (Tag × K)) (n slot : Nat) (ctx : Context K) :
    Local n (action entry n slot ctx).1 := by
  cases entry with
  | none => simp [action,Local,classify]
  | some entry =>
    obtain ⟨tag,key⟩ := entry
    cases tag <;> rcases slot with _ | _ | _ | slot <;>
      simp [action,Local,classify]
    cases hit : ctx key with
    | nil => trivial
    | cons b tail => exact ⟨if b then 2 else 1,rfl⟩

theorem raw_local {key : Nat → Tag → K}
    (mate : Readback.mate g e = some (.port n slot)) (ctx : Context K) :
    Local n (rawMove g key e ctx).1 := by
  simp only [rawMove,mate]
  exact action_local _ n slot ctx

/-- Every non-stuck raw layer has both an actual mate node and a unique
reader label. The existing label_live theorem turns the latter into residence. -/
theorem raw_nonstuck {key : Nat → Tag → K}
    (move : rawMove g key e ctx = (view,next)) (good : view ≠ .stuck) :
    ∃ n slot tag, Readback.mate g e = some (.port n slot) ∧ Readback.label g n = some tag := by
  cases mate : Readback.mate g e with
  | none =>
    have bad : view = .stuck := by
      simpa only [rawMove,mate] using congrArg Prod.fst move.symm
    exact (good bad).elim
  | some endpoint =>
    cases endpoint with
    | pin k =>
      have bad : view = .stuck := by
        simpa only [rawMove,mate] using congrArg Prod.fst move.symm
      exact (good bad).elim
    | port n slot =>
      cases label : Readback.label g n with
      | none =>
        have bad : view = .stuck := by
          simpa [rawMove,mate,label,action,classify] using congrArg Prod.fst move.symm
        exact (good bad).elim
      | some tag => exact ⟨n,slot,tag,rfl,label⟩

theorem raw_binder_owner {key : Nat → Tag → K}
    (mate : Readback.mate g e = some (.port n slot))
    (move : rawMove g key e ctx = (.binder owner,next)) : owner = n := by
  have h := raw_local (key := key) mate ctx
  simpa only [move,Local] using h

theorem raw_abstraction_owner {key : Nat → Tag → K}
    (mate : Readback.mate g e = some (.port n slot))
    (move : rawMove g key e ctx = (.abstraction owner,next)) : owner = n := by
  have h := raw_local (key := key) mate ctx
  simpa only [move,Local] using h

theorem raw_child_port {key : Nat → Tag → K}
    (mate : Readback.mate g e = some (.port n slot))
    (move : rawMove g key e ctx = (view,next)) (child : Child view out) :
    ∃ childSlot, out = .port n childSlot := by
  have h : Local n view := by simpa only [move] using raw_local (key := key) mate ctx
  cases child with
  | follow => exact h
  | lam => subst n; exact ⟨2,rfl⟩
  | app_fn => obtain ⟨f,a,fn,_⟩ := h; exact ⟨f,fn⟩
  | app_arg => obtain ⟨f,a,_,arg⟩ := h; exact ⟨a,arg⟩

end S8S10.PortOrigin.NativeLamObservedGeometry
