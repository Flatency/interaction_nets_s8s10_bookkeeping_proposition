import S8S10.LampingProjectionCore

/-! Indexed syntax assembly without terminal-reference or scheduling imports. -/
namespace S8S10.PortOrigin.AddressReadback
open Lamping
open LampingProjection (encode)

abbrev Query := Lambda.Path → Option AG.AccessShape

/-- Ask about the root constructor, then recurse only into its actual children.
    Fuel bounds syntax depth. The query itself may use a separate traversal. -/
def assemble (ask : Query) : Nat → Lambda.Path → Option Term
  | 0,_ => none
  | k+1,p => do
    match ← ask p with
    | .var i => return .var i
    | .lam => return .lam (← assemble ask k (p ++ [.body]))
    | .app => return .app (← assemble ask k (p ++ [.fn])) (← assemble ask k (p ++ [.arg]))

def Fits (ask : Query) (p : Lambda.Path) : Term → Prop
  | .var i => ask p = some (.var i)
  | .lam b => ask p = some .lam ∧ Fits ask (p ++ [.body]) b
  | .app f a => ask p = some .app ∧ Fits ask (p ++ [.fn]) f ∧ Fits ask (p ++ [.arg]) a

theorem fits_iff (t : Term) (p : Lambda.Path) : Fits ask p t ↔
    ∀ q s, Lambda.subtermAt (encode t) q = some s → ask (p ++ q) = some (AG.syntaxShape s) := by
  induction t generalizing p with
  | var i =>
    constructor
    · intro h q s sub
      cases q with
      | nil => cases sub; simpa using h
      | cons d q => cases d <;> cases sub
    · intro h; simpa using h [] _ rfl
  | lam b ih =>
    constructor
    · rintro ⟨here,body⟩ q s sub
      cases q with
      | nil => cases sub; simpa using here
      | cons d q =>
        cases d with
        | fn | arg => cases sub
        | body => simpa using (ih _).mp body q s sub
    · intro h
      exact ⟨by simpa using h [] _ rfl,(ih _).mpr (fun q s sub => by simpa using h (.body::q) s sub)⟩
  | app f a lf ra =>
    constructor
    · rintro ⟨here,fn,arg⟩ q s sub
      cases q with
      | nil => cases sub; simpa using here
      | cons d q =>
        cases d with
        | body => cases sub
        | fn => simpa using (lf _).mp fn q s sub
        | arg => simpa using (ra _).mp arg q s sub
    · intro h
      exact ⟨by simpa using h [] _ rfl,(lf _).mpr (fun q s sub => by simpa using h (.fn::q) s sub),
        (ra _).mpr (fun q s sub => by simpa using h (.arg::q) s sub)⟩

def depth : Term → Nat
  | .var _ => 1
  | .lam b => depth b + 1
  | .app f a => max (depth f) (depth a) + 1

theorem assembled (k : Nat) (t : Term) (p : Lambda.Path) :
    assemble ask k p = some t ↔ Fits ask p t ∧ depth t ≤ k := by
  induction k generalizing t p with
  | zero => cases t <;> simp [assemble,depth]
  | succ k ih =>
    cases pick : ask p with
    | none => cases t <;> simp [assemble,pick,Fits]
    | some shape =>
      cases shape <;> cases t <;>
        simp [assemble,pick,Fits,depth,Option.bind_eq_some_iff,
          ih, Nat.max_le,and_assoc,and_left_comm,and_comm]

/-- Check the ancestors of the requested address before consulting the
    final cell. A reply on the wrong side of a variable is ignored. -/
def lookup (ask : Query) (p : Lambda.Path) : Lambda.Path → Option AG.AccessShape
  | [] => ask p
  | d::q => match ask p, d with
    | some .lam, .body | some .app, .fn | some .app, .arg => lookup ask (p ++ [d]) q
    | _,_ => none

theorem lookup_of_fits (t : Term) (fit : Fits ask p t) (q : Lambda.Path) :
    lookup ask p q = (Lambda.subtermAt (encode t) q).map AG.syntaxShape := by
  induction t generalizing p q with
  | var i => cases q with
    | nil => exact fit
    | cons d q => cases d <;> simp [lookup,show ask p = some (.var i) from fit,encode,Lambda.subtermAt]
  | lam b ih =>
    obtain ⟨here,body⟩ := fit
    cases q with
    | nil => exact here
    | cons d q => cases d <;> simp [lookup,here,encode,Lambda.subtermAt,ih body]
  | app f a lf ra =>
    obtain ⟨here,fn,arg⟩ := fit
    cases q with
    | nil => exact here
    | cons d q => cases d <;> simp [lookup,here,encode,Lambda.subtermAt,lf fn,ra arg]

theorem unique (left : Fits ask p t) (right : Fits ask p u) : t = u := by
  let k := max (depth t) (depth u)
  exact Option.some.inj (((assembled k t p).mpr ⟨left,Nat.le_max_left ..⟩).symm.trans
    ((assembled k u p).mpr ⟨right,Nat.le_max_right ..⟩))

end S8S10.PortOrigin.AddressReadback
