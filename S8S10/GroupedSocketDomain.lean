import S8S10.GroupedLambdaSockets

namespace S8S10.PortOrigin.GroupedSocketDomain

open GroupedLambdaSockets (Sockets Shell accepts shells unique columns piece locate At read)
open Source (Addr)
open Development (Mark Marked)
open LambdaSocketRows (Row Answer Hit leaves scope now)
open RepeatedLocalHistory (subtree)

/-- Keep all outputs of an option-valued traversal, including order and multiplicity. -/
def Along (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | x :: xs, y :: ys => R x y ∧ Along R xs ys
  | _, _ => False

theorem map_iff {f : α → Option β} {r : α → β → Prop} (point : ∀ x y, r x y ↔ f x = some y)
    (xs : List α) (ys : List β) : Along r xs ys ↔ xs.mapM f = some ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Along]
  | cons x xs ih =>
    cases hx : f x <;> cases ht : xs.mapM f <;> cases ys <;>
      simp [Along,point,hx,ih,ht]

theorem map_mem {f : α → Option β} {xs : List α} {ys : List β} (go : xs.mapM f = some ys) :
    z ∈ ys ↔ ∃ x ∈ xs, f x = some z := by
  induction xs generalizing ys with
  | nil => cases go; simp
  | cons x xs ih =>
    cases hx : f x <;> cases ht : xs.mapM f <;> simp [hx,ht] at go
    subst ys
    simp only [List.mem_cons,ih ht]
    constructor
    · rintro (rfl | ⟨v,mem,hit⟩)
      · exact ⟨x,Or.inl rfl,hx⟩
      · exact ⟨v,Or.inr mem,hit⟩
    · rintro ⟨v,(rfl | mem),hit⟩
      · exact Or.inl (Option.some.inj (hit.symm.trans hx))
      · exact Or.inr ⟨v,mem,hit⟩

theorem unique_iff : unique t s wanted region = some sh ↔ shells t s wanted region = [sh] := by
  unfold unique
  cases h : shells t s wanted region with
  | nil => simp
  | cons x xs => cases xs <;> simp

theorem shell_iff : (a,m,b) ∈ shells t s ticket root ↔
    root.isPrefixOf a = true ∧ subtree s a = some (.lam m b) ∧ accepts t ticket m = true := by
  constructor
  · intro mem
    obtain ⟨q,_,hit⟩ := List.mem_filterMap.mp mem
    by_cases pre : root.isPrefixOf q = true
    · cases sub : subtree s q with
      | none => simp [pre,sub,guard,bind,Option.bind] at hit
      | some obj => cases obj with
        | var | app => simp [pre,sub,guard,bind,Option.bind] at hit
        | lam n v =>
          by_cases ok : accepts t ticket n = true
          · simp [pre,sub,ok,guard] at hit
            obtain ⟨rfl,rfl,rfl⟩ := hit; exact ⟨pre,sub,ok⟩
          · simp [pre,sub,ok,guard,bind,Option.bind] at hit
    · simp [pre,guard,bind,Option.bind] at hit
  · rintro ⟨pre,sub,ok⟩
    have atM : RepeatedSource.markAt s a = some m := by
      simpa using (DynamicBinderPorts.under sub []).trans (show RepeatedSource.markAt (.lam m b) [] = some m from rfl)
    exact List.mem_filterMap.mpr ⟨a,SourceMarkWords.address_mem atM,by simp [pre,sub,ok,guard]⟩

theorem column_members (found : columns t s pos a neg = some vs) :
    (path,x) ∈ vs ↔ ∃ ticket ∈ neg, ∃ sh : Shell, unique t s ticket (scope pos ticket a) = some sh ∧
      ∃ q n, path = [Branch.body] ++ q ∧ subtree sh.2.2 q = some (.var x n) := by
  obtain ⟨ss,go,h⟩ := Option.bind_eq_some_iff.mp found
  cases h
  simp only [List.mem_flatMap,map_mem go,LambdaSocketGeometry.leaf_iff]
  constructor
  · rintro ⟨sh,⟨ticket,mem,hit⟩,var_⟩; exact ⟨ticket,mem,sh,hit,var_⟩
  · rintro ⟨ticket,mem,sh,hit,var_⟩; exact ⟨sh,⟨ticket,mem,hit⟩,var_⟩

/-- A wire on an arm comes from a specific positive copy and a leaf of a
    specific negative copy. Actual lexical ownership decides its membership. -/
def Wire (t : Term) (s : Marked) (k : Sockets) (i j : Bool) (h : Hit) : Prop :=
  ∃ p ∈ k.positive.get i, ∃ root : Shell, unique t s p [] = some root ∧
    ∃ n ∈ k.negative.get j, ∃ sh : Shell, unique t s n (scope p n root.1) = some sh ∧
      (∃ q idx, h.path = [Branch.body] ++ q ∧ subtree sh.2.2 q = some (.var h.varMark idx)) ∧
      h.binder = root.2.1 ∧ VariablePortReference.owner s h.varMark = some h.binder

theorem splitPiece (ok : piece t s negative p = some r) :
      ∃ root : Shell, unique t s p [] = some root ∧ r.binder = root.2.1 ∧
        ∀ j, columns t s p root.1 (negative.get j) = some (r.columns.get j) := by
    obtain ⟨root,hp,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨l,hl,tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨v,hv,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact ⟨root,hp,rfl,fun j => by cases j; exact hl; exact hv⟩

theorem group_iff (located : locate t s k i = some rows) (found : read rows s = some ans) :
    (∃ a ∈ ans, h ∈ a.get j) ↔ Wire t s k i j h := by
  have all : (k.positive.get i).mapM (piece t s k.negative) = some rows := by
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp located
    exact tail
  constructor
  · rintro ⟨a,mem,hit⟩
    obtain ⟨r,rm,got⟩ := (map_mem found).mp mem
    obtain ⟨p,pm,pr⟩ := (map_mem all).mp rm
    obtain ⟨root,atP,bind,cols⟩ := splitPiece pr
    obtain ⟨v,b,edge⟩ := (LambdaSocketRows.entry got).mp hit
    obtain ⟨n,nm,sh,atN,leaf⟩ := (column_members (cols j)).mp v
    exact ⟨p,pm,root,atP,n,nm,sh,atN,leaf,b.trans bind,edge⟩
  · rintro ⟨p,pm,root,atP,n,nm,sh,atN,leaf,b,edge⟩
    have individual {α β : Type} {v : α} {f : α → Option β} {ls : List α} {rs : List β} (go : ls.mapM f = some rs)
        (mem : v ∈ ls) : ∃ y, f v = some y := by
      induction ls generalizing rs with
      | nil => contradiction
      | cons z zs ih =>
        cases first : f z <;> cases rest : zs.mapM f <;> simp [first,rest] at go
        rcases List.mem_cons.mp mem with rfl | tail
        · exact ⟨_,first⟩
        · exact ih rest tail
    obtain ⟨r,pr⟩ := individual all pm
    have rm := (map_mem all).mpr ⟨_,pm,pr⟩
    obtain ⟨a,got⟩ := individual found rm
    obtain ⟨root',eq,bind,cols⟩ := splitPiece pr
    cases Option.some.inj (eq.symm.trans atP)
    exact ⟨a,(map_mem found).mpr ⟨_,rm,got⟩,(LambdaSocketRows.entry got).mpr
      ⟨(column_members (cols j)).mpr ⟨_,nm,_,atN,leaf⟩,b.trans bind.symm,edge⟩⟩

end S8S10.PortOrigin.GroupedSocketDomain
