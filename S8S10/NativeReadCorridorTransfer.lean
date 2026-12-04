import S8S10.NativeKeyedReadCore

/-! A finite proof-only composition interface for the existing executable
reader. Local wire proofs can certify that an old reader takes a bounded
number of transparent steps before presenting the new reader's layer. -/
namespace S8S10.PortOrigin.NativeReadCorridorTransfer

open FanContext (Context)
open NativeBalancedFanRead (positions)

abbrev Cursor (K : Type u) := Endpoint × Context K
abbrev Move (K : Type u) := Endpoint → Context K → Readback.View × Context K
abbrev read (m : Move K) := NativeBalancedFanRead.decode m

/-- Only transparent hops are traversed. Temporary stack changes are
allowed; the target cursor specifies the actual final stack. -/
inductive Skip (m : Move K) : Nat → Cursor K → Cursor K → Prop where
  | nil : Skip m 0 p p
  | next (h : m p.1 p.2 = (.follow q.1,q.2)) (tail : Skip m n q r) : Skip m (n+1) p r

theorem Skip.add (path : Skip m n p q) (k : Nat) (env : List Nat) :
    read m (k+n) env p.2 p.1 = read m k env q.2 q.1 := by
  induction path with
  | nil => rfl
  | next h tail ih =>
    change read m (k + _).succ env _ _ = _
    simpa only [read, NativeBalancedFanRead.decode.eq_2, h] using ih

/-- Successful old read implies enough fuel to run through every hop. -/
theorem Skip.consume (path : Skip m n p q) (hit : read m k env p.2 p.1 = some t) :
    ∃ rest, k = rest+n ∧ read m rest env q.2 q.1 = some t := by
  induction path generalizing k with
  | nil => exact ⟨k,rfl,hit⟩
  | next h tail ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      obtain ⟨rest,eq,left⟩ := ih (by simpa only [read,NativeBalancedFanRead.decode.eq_2,h] using hit)
      exact ⟨rest,by omega,left⟩

def Children (ok : Endpoint → Prop) : Readback.View → Prop
  | .abstraction n => ok (.port n 2)
  | .application f a => ok f ∧ ok a
  | .follow e => ok e
  | _ => True

/-- A local simulation certificate, stated on individual moves and wires,
not on results of recursive reads. Stuck layers are preserved too. -/
def Layers (old new : Move K) (ok : Endpoint → Prop) (bound : Nat) : Prop :=
  ∀ e ctx, ok e →
    ∃ n p, n ≤ bound ∧ Skip old n (e,ctx) p ∧
      old p.1 p.2 = new e ctx ∧ Children ok (new e ctx).1

theorem mono (hit : read m k env ctx e = some t) (h : k ≤ l) :
    read m l env ctx e = some t := by
  induction k generalizing l env ctx e t with
  | zero => contradiction
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      have le : k ≤ l := by omega
      rcases move : m e ctx with ⟨v,c⟩
      cases v <;> simp only [read,NativeBalancedFanRead.decode.eq_2,move] at hit ⊢
      case stuck => contradiction
      case binder => exact hit
      case abstraction =>
        obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp hit
        simp only [ih body le,Option.map_some]
      case application =>
        obtain ⟨f,fn,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨a,arg,rfl⟩ := Option.map_eq_some_iff.mp rest
        simp only [ih fn le,ih arg le,Option.bind_some,Option.map_some]
      case follow => exact ih hit le

/-- An old read transfers at the same fuel: erasing corridors does not
require extra reader steps. -/
theorem forward (layers : Layers old new ok bound) (root : ok e)
    (hit : read old k env ctx e = some t) : read new k env ctx e = some t := by
  induction k using Nat.strongRecOn generalizing env ctx e t with
  | ind k ih =>
    obtain ⟨n,p,_,walk,same,valid⟩ := layers e ctx root
    obtain ⟨rest,eq,actual⟩ := walk.consume hit
    cases rest with
    | zero => contradiction
    | succ rest =>
      have lt : rest < k := by omega
      have le : rest+1 ≤ k := by omega
      apply mono (k := rest+1) _ le
      rcases layer : new e ctx with ⟨v,next⟩
      rw [layer] at same valid
      cases v <;> simp only [read,NativeBalancedFanRead.decode.eq_2,same,layer] at actual ⊢
      case stuck => contradiction
      case binder => exact actual
      case abstraction =>
        obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp actual
        simp only [ih rest lt valid body,Option.map_some]
      case application =>
        obtain ⟨f,fn,remaining⟩ := Option.bind_eq_some_iff.mp actual
        obtain ⟨a,arg,rfl⟩ := Option.map_eq_some_iff.mp remaining
        simp only [ih rest lt valid.1 fn,ih rest lt valid.2 arg,Option.bind_some,Option.map_some]
      case follow => exact ih rest lt valid actual

/-- Expansion costs at most bound+1 old steps for each new reader layer.
This is a reader fuel bound, not a BK runtime-cost bound. -/
theorem backward (layers : Layers old new ok bound) (root : ok e)
    (hit : read new k env ctx e = some t) : read old ((bound+1)*k) env ctx e = some t := by
  induction k generalizing env ctx e t with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨n,p,short,walk,same,valid⟩ := layers e ctx root
    have le : ((bound+1)*k+1)+n ≤ (bound+1)*(k+1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    apply mono (k := ((bound+1)*k+1)+n) _ le
    rw [walk.add]
    rcases layer : new e ctx with ⟨v,next⟩
    rw [layer] at same valid
    cases v <;> simp only [read,NativeBalancedFanRead.decode.eq_2,same,layer] at hit ⊢
    case stuck => contradiction
    case binder => exact hit
    case abstraction =>
      obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp hit
      simp only [ih valid body,Option.map_some]
    case application =>
      obtain ⟨f,fn,remaining⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨a,arg,rfl⟩ := Option.map_eq_some_iff.mp remaining
      simp only [ih valid.1 fn,ih valid.2 arg,Option.bind_some,Option.map_some]
    case follow => exact ih valid hit

theorem iff_readable (layers : Layers old new ok bound) (root : ok e) :
    (∃ k, read old k env ctx e = some t) ↔ (∃ k, read new k env ctx e = some t) :=
  ⟨fun ⟨k,hit⟩ => ⟨k,forward layers root hit⟩,
   fun ⟨_,hit⟩ => ⟨_,backward layers root hit⟩⟩

end S8S10.PortOrigin.NativeReadCorridorTransfer
