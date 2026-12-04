import S8S10.GroupedSocketDomain

namespace S8S10.PortOrigin.UniqueSourceUse

open Source (Addr binderAt subtermAt usesOf)
open Development (Marked Mark)
open FiniteSourceHistory (addresses)

/-- An ordered syntax walk visits every variable address exactly once. -/
private theorem enumeration (V : Term → Addr → List Addr)
    (v : ∀ k p, V (.var k) p = [p]) (l : ∀ b p, V (.lam b) p = V b (p ++ [.body]))
    (a : ∀ f x p, V (.app f x) p = V f (p ++ [.fn]) ++ V x (p ++ [.arg])) (t : Term) (base : Addr) :
    (V t base).Nodup ∧ (∀ p, p ∈ V t base ↔ ∃ tail k, p = base ++ tail ∧ subtermAt t tail = some (.var k)) := by
  induction t generalizing base with
  | var n =>
    rw [v]; refine ⟨by simp,fun p => ?_⟩
    constructor
    · rintro h; obtain rfl := List.mem_singleton.mp h; exact ⟨[],n,by simp,rfl⟩
    · rintro ⟨q,k,rfl,at_⟩; cases q with
      | nil => simp
      | cons d q => cases d <;> cases at_
  | lam b ih =>
    rw [l]; obtain ⟨nd,m⟩ := ih (base ++ [.body]); refine ⟨nd,fun p => ?_⟩
    rw [m]; constructor
    · rintro ⟨q,k,eq,at_⟩; exact ⟨.body::q,k,by simpa using eq,at_⟩
    · rintro ⟨q,k,eq,at_⟩; cases q with
      | nil => cases at_
      | cons d q => cases d <;> first | exact ⟨q,k,by simpa using eq,at_⟩ | contradiction
  | app f x ih ij =>
    rw [a]; obtain ⟨lf,mf⟩ := ih (base ++ [.fn]); obtain ⟨rx,mx⟩ := ij (base ++ [.arg])
    refine ⟨List.nodup_append.mpr ⟨lf,rx,?_⟩,fun p => ?_⟩
    · intro p hp q hq eq
      obtain ⟨u,_,rfl,_⟩ := (mf _).mp hp
      obtain ⟨z,_,rfl,_⟩ := (mx _).mp hq
      simp at eq
    · rw [List.mem_append,mf,mx]
      constructor
      · rintro (⟨q,k,eq,at_⟩ | ⟨q,k,eq,at_⟩)
        · exact ⟨.fn::q,k,by simpa using eq,at_⟩
        · exact ⟨.arg::q,k,by simpa using eq,at_⟩
      · rintro ⟨q,k,eq,at_⟩; cases q with
        | nil => cases at_
        | cons d q => cases d with
          | body => contradiction
          | fn => exact Or.inl ⟨q,k,by simpa using eq,at_⟩
          | arg => exact Or.inr ⟨q,k,by simpa using eq,at_⟩

private theorem filtered {V : Term → Addr → List Addr} (v : ∀ k p, V (.var k) p = [p])
    (l : ∀ a p, V (.lam a) p = V a (p ++ [.body]))
    (a : ∀ x y p, V (.app x y) p = V x (p ++ [.fn]) ++ V y (p ++ [.arg])) (t : Term) (b : Addr) :
    let xs := (V t []).filter (fun p => binderAt t p == some b)
    xs.Nodup ∧ ∀ p, p ∈ xs ↔ binderAt t p = some b := by
  obtain ⟨nd,mem⟩ := enumeration V v l a t []
  refine ⟨nd.sublist List.filter_sublist,fun p => ?_⟩
  simp only [List.mem_filter,beq_iff_eq]
  refine ⟨And.right,fun at_ => ⟨?_,at_⟩⟩
  obtain ⟨body,q,rfl,lam,var_⟩ := LexicalSubterm.binder_iff.mp at_
  exact (mem _).mpr ⟨_,_,rfl,(LampingProjection.descend lam (.body::q)).trans var_⟩

theorem uses (t : Term) (b : Addr) : (usesOf t b).Nodup ∧ ∀ p, p ∈ usesOf t b ↔ binderAt t p = some b :=
  filtered (by intros; rfl) (by intros; rfl) (by intros; rfl) t b

theorem addresses_nodup (s : Marked) : (addresses s).Nodup := by
  induction s with
  | var => simp [addresses]
  | lam m b ih =>
    simp only [addresses,List.nodup_cons,List.mem_map]
    exact ⟨by simp,ih.map _ (fun _ _ neq eq => neq (List.cons.inj eq).2)⟩
  | app m f a ih ij =>
    simp only [addresses,List.nodup_cons,List.mem_append,List.mem_map]
    refine ⟨by simp,List.nodup_append.mpr ⟨ih.map _ (fun _ _ neq eq => neq (List.cons.inj eq).2),ij.map _ (fun _ _ neq eq => neq (List.cons.inj eq).2),?_⟩⟩
    intro _ first _ second eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp first
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp second
    cases eq

theorem only_one (nd : xs.Nodup) (mem : x ∈ xs) (one : ∀ y ∈ xs, y = x) : xs = [x] := by
  cases xs with
  | nil => contradiction
  | cons h t =>
    have eq := one h (.head _)
    subst h
    cases t with
    | nil => rfl
    | cons a as_ =>
      obtain rfl := one a (.tail _ (.head _))
      exact False.elim ((List.nodup_cons.mp nd).1 (.head _))

theorem own_fork (lex : binderAt t use = some b) : GroupedLambdaSockets.fork t use [use] = true := by
  apply GroupedLambdaSockets.fork_iff.mpr
  exact ⟨b,lex,only_one ((uses t b).1.sublist List.filter_sublist)
    (List.mem_filter.mpr ⟨((uses t b).2 _).mpr lex,by simp⟩)
    (fun _ h => by simpa using (List.mem_filter.mp h).2)⟩

end S8S10.PortOrigin.UniqueSourceUse
