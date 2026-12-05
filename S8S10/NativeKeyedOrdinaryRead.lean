import S8S10.NativeKeyedLexicalFootprint

namespace S8S10.PortOrigin.NativeKeyedOrdinaryRead

open NativeBalancedFanRead (positions rawRead rawMove decode)
open NativeKeyedObservedKeys (ordinary_layer)

private def size : Term → Nat
  | .var _ => 1
  | .lam b => size b + 1
  | .app f a => size f + size a + 1

/-- Traverse the ordinary syntax without consulting any lexical environment.
A successful subtree at the same cursor has a fixed size, even when the
lexical environment and fuel differ. -/
private def count (g : Net Tag) : Nat → Endpoint → Option Nat
  | 0, _ => none
  | k+1, e =>
    match DemandTransparentRead.view g e with
    | .stuck => none
    | .binder _ => some 1
    | .abstraction n => (count g k (.port n 2)).map (· + 1)
    | .application f a => (count g k f).bind fun x => (count g k a).map (x + · + 1)
    | .follow e' => count g k e'

private theorem count_of_read
    (ok : DemandTransparentRead.readAt g k env e = some v) (le : k ≤ m) :
    count g m e = some (size v) := by
  induction k generalizing m env e v with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have small : k ≤ m := by omega
    cases h : DemandTransparentRead.view g e <;>
      simp only [DemandTransparentRead.readAt,count,h] at ok ⊢
    case stuck => contradiction
    case binder =>
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
      rfl
    case abstraction =>
      obtain ⟨_,child,rfl⟩ := Option.map_eq_some_iff.mp ok
      simp [ih child small,size]
    case application =>
      obtain ⟨_,lf,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,rt,rfl⟩ := Option.map_eq_some_iff.mp rest
      simp [ih lf small,ih rt small,size]
    case follow => exact ih ok small

private theorem same_size
    (old : DemandTransparentRead.readAt g k env e = some v)
    (new : DemandTransparentRead.readAt g j env' e = some w) : size v = size w :=
  Option.some.inj ((count_of_read old (Nat.le_max_left k j)).symm.trans
    (count_of_read new (Nat.le_max_right k j)))

private theorem mem_positions : i ∈ positions env n ↔ env[i]? = some n := by
  constructor
  · intro member
    obtain ⟨⟨x,j⟩,inside,chosen⟩ := List.mem_filterMap.mp member
    change (if x = n then some j else none) = some i at chosen
    split at chosen <;> try contradiction
    cases Option.some.inj chosen
    exact (by assumption : x = n) ▸ List.mk_mem_zipIdx_iff_getElem?.mp inside
  · intro inside
    exact List.mem_filterMap.mpr ⟨(n,i),List.mk_mem_zipIdx_iff_getElem?.2 inside,by simp⟩

private theorem positions_nodup (env : List Nat) (n : Nat) : (positions env n).Nodup := by
  have sub : (positions env n).Sublist (env.zipIdx.map Prod.snd) := by
    unfold positions
    generalize env.zipIdx = pairs
    induction pairs with
    | nil => exact .slnil
    | cons p ps ih =>
      obtain ⟨x,i⟩ := p
      by_cases eq : x = n
      · simpa only [List.filterMap_cons,eq,if_pos rfl,List.map_cons] using List.Sublist.cons₂ i ih
      · simpa only [List.filterMap_cons,if_neg eq,List.map_cons] using List.Sublist.cons i ih
  have indices : (env.zipIdx.map Prod.snd).Nodup := by simp [List.zipIdx_map_snd,List.nodup_range']
  exact indices.sublist sub

private theorem positions_single (nd : env.Nodup) (hit : env[i]? = some n) : positions env n = [i] := by
  have hm := mem_positions.mpr hit
  cases h : positions env n with
  | nil => simp [h] at hm
  | cons j js =>
    have hj : j ∈ positions env n := by simp [h]
    have same := List.getElem?_inj (List.getElem?_eq_some_iff.mp hit).1 nd
      (hit.trans (mem_positions.mp hj).symm)
    subst j
    cases js with
    | nil => simp
    | cons l ls =>
      have hl : l ∈ positions env n := by simp [h]
      have same := List.getElem?_inj (List.getElem?_eq_some_iff.mp hit).1 nd
        (hit.trans (mem_positions.mp hl).symm)
      subst l
      have no := positions_nodup env n
      rw [h] at no
      simp at no

private def Older (g : Net Tag) (env : List Nat) (v : Term) : Prop :=
  ∀ n ∈ env, ∃ k scope body, DemandTransparentRead.readAt g k scope (.port n 2) = some body ∧
    size v ≤ size body

private theorem Older.child (old : Older g env v) (le : size u ≤ size v) : Older g env u := by
  intro n mem
  obtain ⟨k,scope,body,read,above⟩ := old n mem
  exact ⟨k,scope,body,read,Nat.le_trans le above⟩

variable [DecidableEq K] {key : Nat → Tag → K}

private theorem translate
    (ok : DemandTransparentRead.readAt g k env e = some v)
    (nd : env.Nodup) (old : Older g env v) :
    rawRead g key k env ctx e = some v := by
  induction k generalizing env e v ctx with
  | zero => contradiction
  | succ k ih =>
    have visible : DemandTransparentRead.view g e ≠ .stuck := by
      intro no
      simp [DemandTransparentRead.readAt,no] at ok
    have pair := (ordinary_layer (key := key) (ctx := ctx) visible).2
    obtain ⟨q,next,step⟩ : ∃ q next, rawMove g key e ctx = (q,next) := ⟨_,_,rfl⟩
    have view : DemandTransparentRead.view g e = q := by simpa only [step] using pair.symm
    change NativeBalancedFanRead.decode (rawMove g key) (Nat.succ k) env ctx e = some v
    rw [NativeBalancedFanRead.decode.eq_2,step]
    cases q <;> simp only [DemandTransparentRead.readAt, view] at ok
    case stuck => contradiction
    case binder n =>
      obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp ok
      have hidx : env[i.val]? = some n := List.getElem?_eq_some_iff.mpr
        ⟨i.isLt,(List.finIdxOf?_eq_some_iff.mp hi).1⟩
      change (match NativeBalancedFanRead.positions env n with | [j] => some (Term.var j) | _ => none) = some (Term.var i.val)
      rw [positions_single nd hidx]
    case abstraction n =>
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp ok
      have fresh : n ∉ env := by
        intro mem
        obtain ⟨_,_,_,prior,above⟩ := old n mem
        have same := same_size read prior
        simp only [size] at above
        omega
      have more : Older g (n::env) b := by
        intro j mem
        rcases List.mem_cons.mp mem with rfl|mem'
        · exact ⟨k,j::env,b,read,Nat.le_refl _⟩
        · exact old.child (by change size b ≤ size b + 1; omega) j mem'
      exact Option.map_eq_some_iff.mpr ⟨b,ih read (List.nodup_cons.mpr ⟨fresh,nd⟩) more,rfl⟩
    case application =>
      obtain ⟨f,lf,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨a,rt,rfl⟩ := Option.map_eq_some_iff.mp rest
      have l := ih lf nd (old.child (by simp only [size]; omega)) (ctx := next)
      have r := ih rt nd (old.child (by simp only [size]; omega)) (ctx := next)
      simp [l,r]
    case follow => exact ih ok nd old

/-- Every finite demand-transparent read from an empty environment has an
identical keyed read. No well-formedness or contact rule is needed. The
ordinary cursor cannot revisit a lambda in its own environment: the same
body cursor has the same finite size, but is a proper descendant. -/
theorem of_transparent (ok : DemandTransparentRead.readAt g k [] e = some v) :
    rawRead g key k [] ctx e = some v :=
  translate ok (by simp) (by intro _ h; cases h)

theorem of_ordinary (ok : Readback.readAt g k [] e = some v) :
    rawRead g key k [] ctx e = some v :=
  of_transparent (DemandTransparentRead.of_ordinary ok)

/-- Fuel bounds depth only, so two successful decodings of a fixed
operational cursor have the same term. -/
theorem decode_unique
    (left : NativeBalancedFanRead.decode move k env ctx e = some v)
    (right : NativeBalancedFanRead.decode move m env ctx e = some w) : v = w := by
  induction k generalizing m env ctx e v w with
  | zero => contradiction
  | succ k ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      rw [NativeBalancedFanRead.decode.eq_2] at left right
      obtain ⟨form,next,step⟩ : ∃ form next, move e ctx = (form,next) := ⟨_,_,rfl⟩
      rw [step] at left right
      cases form with
      | stuck => contradiction
      | binder n => exact Option.some.inj (left.symm.trans right)
      | abstraction n =>
        obtain ⟨_,l,rfl⟩ := Option.map_eq_some_iff.mp left
        obtain ⟨_,r,rfl⟩ := Option.map_eq_some_iff.mp right
        exact congrArg Term.lam (ih l r)
      | application f a =>
        obtain ⟨_,lf,lr⟩ := Option.bind_eq_some_iff.mp left
        obtain ⟨_,la,rfl⟩ := Option.map_eq_some_iff.mp lr
        obtain ⟨_,rf,rr⟩ := Option.bind_eq_some_iff.mp right
        obtain ⟨_,ra,rfl⟩ := Option.map_eq_some_iff.mp rr
        rw [ih lf rf,ih la ra]
      | follow p => exact ih left right

theorem agrees (key : Nat → Tag → K) (ordinary : Readback.readAt g k [] e = some v)
    (keyed : rawRead g key m [] ctx e = some w) : v = w :=
  decode_unique (of_ordinary ordinary) keyed

end S8S10.PortOrigin.NativeKeyedOrdinaryRead
