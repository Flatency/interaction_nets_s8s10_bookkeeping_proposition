import S8S10.LambdaSocketRows

namespace S8S10.PortOrigin.LambdaSocketGeometry

open Source (Addr)
open Development (Mark Marked)
open RepeatedLocalHistory (subtree)
open LambdaSocketRows

theorem shell_iff : (a,m,b) ∈ shells s t ticket root ↔
    root.isPrefixOf a = true ∧ subtree s a = some (.lam m b) ∧ accepts t ticket m = true := by
  constructor
  · intro mem
    obtain ⟨q,_,hit⟩ := List.mem_filterMap.mp mem
    by_cases prefix_ : root.isPrefixOf q = true
    · cases sub : subtree s q with
      | none => simp [prefix_,sub,guard,bind,Option.bind] at hit
      | some z => cases z with
        | var | app => simp [prefix_,sub,guard,bind,Option.bind] at hit
        | lam n v =>
          by_cases pass : accepts t ticket n = true
          · simp [prefix_,sub,pass,guard] at hit
            obtain ⟨rfl,rfl,rfl⟩ := hit; exact ⟨prefix_,sub,pass⟩
          · simp [prefix_,sub,pass,guard,bind,Option.bind] at hit
    · simp [prefix_,guard,bind,Option.bind] at hit
  · rintro ⟨prefix_,sub,pass⟩
    have atM : RepeatedSource.markAt s a = some m := by
      simpa using (DynamicBinderPorts.under sub []).trans (show RepeatedSource.markAt (.lam m b) [] = some m from rfl)
    exact List.mem_filterMap.mpr ⟨a,SourceMarkWords.address_mem atM,by simp [prefix_,sub,pass,guard]⟩

/-- Every variable beneath the decoded body socket is considered at
    its own position. Constructor tests do not inspect the variable's binder. -/
theorem leaf_iff (s : Marked) : (p,x) ∈ leaves base s ↔
    ∃ q n, p = base ++ q ∧ subtree s q = some (.var x n) := by
  induction s generalizing base with
  | var m k =>
    constructor
    · intro mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      exact ⟨[],k,by simp,rfl⟩
    · rintro ⟨q,n,rfl,leaf⟩
      cases q with
      | nil => cases leaf; simp [leaves]
      | cons d q => cases d <;> cases leaf
  | lam m b ih =>
    rw [leaves,ih]
    constructor
    · rintro ⟨q,n,eq,sub⟩; exact ⟨.body::q,n,by simpa using eq,sub⟩
    · rintro ⟨q,n,eq,sub⟩
      cases q with
      | nil => cases sub
      | cons d q => cases d <;> first | cases sub | exact ⟨q,n,by simpa using eq,sub⟩
  | app m f a ih ij =>
    rw [leaves,List.mem_append,ih,ij]
    constructor
    · rintro (⟨q,n,eq,sub⟩ | ⟨q,n,eq,sub⟩)
      · exact ⟨.fn::q,n,by simpa using eq,sub⟩
      · exact ⟨.arg::q,n,by simpa using eq,sub⟩
    · rintro ⟨q,n,eq,sub⟩
      cases q with
      | nil => cases sub
      | cons d q => cases d with
        | body => cases sub
        | fn => exact Or.inl ⟨q,n,by simpa using eq,sub⟩
        | arg => exact Or.inr ⟨q,n,by simpa using eq,sub⟩

structure Domain (t : Term) (s : Marked) (tickets : Sockets) (i : Bool) (row : Row) where
  root : Addr
  body : Marked
  positive : shells s t (tickets.positive.get i) [] = [(root,row.binder,body)]
  columns : ∀ j, ∃ a m b, shells s t (tickets.negative.get j) (scope (tickets.positive.get i) (tickets.negative.get j) root) = [(a,m,b)] ∧
    row.columns.get j = leaves [.body] b

private theorem column_iff : column t s pos neg root = some vs ↔ ∃ a m b,
    shells s t neg (scope pos neg root) = [(a,m,b)] ∧ vs = leaves [.body] b := by
  constructor
  · intro hit
    unfold column at hit
    split at hit <;> try contradiction
    cases hit
    exact ⟨_,_,_,by assumption,rfl⟩
  · rintro ⟨a,m,b,atC,rfl⟩
    simp [column,atC]

/-- The window succeeds exactly on the independently located lambda
    occurrences and complete variable lists of the two body sockets. -/
theorem locate_iff : locate t s tickets i = some row ↔ Nonempty (Domain t s tickets i row) := by
  constructor
  · intro got
    unfold locate at got
    dsimp only at got
    split at got <;> try contradiction
    obtain ⟨l,hl,h⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨r,hr,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact ⟨⟨_,_,by assumption,fun j => by cases j; exact column_iff.mp hl; exact column_iff.mp hr⟩⟩
  · rintro ⟨d⟩
    have left := column_iff.mpr (d.columns false)
    have right := column_iff.mpr (d.columns true)
    cases row with | mk m cols =>
      cases cols with | mk l r =>
        change column t s (tickets.positive.get i) tickets.negative.first d.root = some l at left
        change column t s (tickets.positive.get i) tickets.negative.second d.root = some r at right
        simp [locate,d.positive,left,right]

end S8S10.PortOrigin.LambdaSocketGeometry
