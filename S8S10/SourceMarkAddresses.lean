import S8S10.SourceMarkWords
import S8S10.CompiledForkBeta

namespace S8S10.PortOrigin.SourceMarkWords

open Source (Addr)
open Development (Mark Marked)
open CompiledForkBeta (stamp)
open RepeatedSource (markAt)

private theorem stamp_word (t : Term) (base : Addr) (hit : w ∈ words (stamp base t)) :
    ∃ rest, w = [base ++ rest] := by
  induction t generalizing base with
  | var =>
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨[],by simp [code]⟩
  | lam b ih =>
    rcases List.mem_cons.mp hit with rfl | inside
    · exact ⟨[],by simp [code]⟩
    · obtain ⟨tail,rfl⟩ := ih _ inside
      exact ⟨.body :: tail,by simp⟩
  | app f a hf ha =>
    rcases List.mem_cons.mp hit with rfl | inside
    · exact ⟨[],by simp [code]⟩
    · rcases List.mem_append.mp inside with left | right
      · obtain ⟨tail,rfl⟩ := hf _ left
        exact ⟨.fn :: tail,by simp⟩
      · obtain ⟨tail,rfl⟩ := ha _ right
        exact ⟨.arg :: tail,by simp⟩

private theorem parent_independent (d : Branch)
    (inside : w ∈ words (stamp (base ++ [d]) t)) : Independent [base] w := by
  obtain ⟨tail,rfl⟩ := stamp_word _ _ inside
  simp [Independent,List.cons_prefix_cons,List.append_assoc]

private theorem stamp_free (t : Term) (base : Addr) : Free (words (stamp base t)) := by
  induction t generalizing base with
  | var => exact List.pairwise_singleton ..
  | lam b ih =>
    exact List.pairwise_cons.mpr ⟨fun _ inside => parent_independent .body inside,ih _⟩
  | app f a hf ha =>
    apply List.pairwise_cons.mpr
    constructor
    · intro _ inside
      exact (List.mem_append.mp inside).elim (parent_independent .fn) (parent_independent .arg)
    · apply List.pairwise_append.mpr
      refine ⟨hf _,ha _,?_⟩
      intro x hx y hy
      obtain ⟨l,rfl⟩ := stamp_word _ _ hx
      obtain ⟨r,rfl⟩ := stamp_word _ _ hy
      simp [Independent,List.cons_prefix_cons,List.append_assoc]

/-- Initial syntax words are single original addresses, distinct at every
    node, including the full subtrees underneath either application arm. -/
theorem initial_free (t : Term) : Free (words (FiniteSourceHistory.initial t)) := by
  have eq : FiniteSourceHistory.initial t = stamp [] t := by
    simpa [RepeatedLocalHistory.subtree, Source.subtermAt] using CompiledForkBeta.initial_subtree t []
  rw [eq]
  exact stamp_free t []

private def entries (base : Addr) : Marked → List (Addr × Mark)
  | .var m _ => [(base,m)]
  | .lam m b => (base,m) :: entries (base ++ [.body]) b
  | .app m f a => (base,m) :: (entries (base ++ [.fn]) f ++ entries (base ++ [.arg]) a)

private theorem entries_words (s : Marked) (base : Addr) :
    (entries base s).map (fun e => code e.2) = words s := by
  induction s generalizing base with
  | var => rfl
  | lam _ _ ih => simp [entries,words,ih]
  | app _ _ _ hf ha => simp [entries,words,hf,ha]

private theorem read_entry (s : Marked) (p base : Addr) (h : markAt s p = some m) :
    (base ++ p,m) ∈ entries base s := by
  induction p generalizing base s with
  | nil =>
    cases s <;> cases h <;> simp [entries]
  | cons d ds ih =>
    have extend (e : Branch) : (base ++ [e]) ++ ds = base ++ e :: ds := List.append_assoc .. 
    cases s with
    | var => cases d <;> contradiction
    | lam n b =>
      cases d <;> try contradiction
      exact List.mem_cons_of_mem _ ((extend .body) ▸ ih b (base ++ [.body]) h)
    | app n f a =>
      cases d with
      | body => contradiction
      | fn =>
        exact List.mem_cons_of_mem _ (List.mem_append_left _ ((extend .fn) ▸ ih f (base ++ [.fn]) h))
      | arg =>
        exact List.mem_cons_of_mem _ (List.mem_append_right _ ((extend .arg) ▸ ih a (base ++ [.arg]) h))

theorem word_mem (read : markAt s p = some m) : code m ∈ words s := by
  rw [← entries_words s []]
  exact List.mem_map.mpr ⟨_,read_entry s p [] read,rfl⟩

theorem exists_read_of_mem (mem : w ∈ words s) :
    ∃ p m, markAt s p = some m ∧ code m = w := by
  induction s with
  | var m i => exact ⟨[],m,rfl,(List.mem_singleton.mp mem).symm⟩
  | lam m b ih =>
    rcases List.mem_cons.mp mem with rfl | child
    · exact ⟨[],m,rfl,rfl⟩
    · obtain ⟨p,n,read,eq⟩ := ih child
      exact ⟨.body :: p,n,read,eq⟩
  | app m f a hf ha =>
    rcases List.mem_cons.mp mem with rfl | child
    · exact ⟨[],m,rfl,rfl⟩
    · rcases List.mem_append.mp child with fn | arg
      · obtain ⟨p,n,read,eq⟩ := hf fn
        exact ⟨.fn :: p,n,read,eq⟩
      · obtain ⟨p,n,read,eq⟩ := ha arg
        exact ⟨.arg :: p,n,read,eq⟩

private theorem same_entry (xs : List (Addr × Mark))
    (free : xs.Pairwise (fun x y => Independent (code x.2) (code y.2)))
    (left : (p,m) ∈ xs) (right : (q,n) ∈ xs) (pref : code m <+: code n) : p = q := by
  induction xs with
  | nil => contradiction
  | cons e xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp free
    rcases List.mem_cons.mp left with eq | hl <;> rcases List.mem_cons.mp right with eq' | hr
    · exact congrArg Prod.fst (eq.trans eq'.symm)
    · subst e; exact ((head _ hr).1 pref).elim
    · subst e; exact ((head _ hl).2 pref).elim
    · exact ih tail hl hr

/-- Two coexisting nodes whose complete mark words are prefix-comparable
    occupy the same current address. -/
theorem path_eq_of_prefix (h : Free (words s)) (left : markAt s p = some m)
    (right : markAt s q = some n) (pref : code m <+: code n) : p = q := by
  rw [Free, ← entries_words s []] at h
  exact same_entry (entries [] s) (List.pairwise_map.mp h) (read_entry s p [] left)
    (read_entry s q [] right) pref

end S8S10.PortOrigin.SourceMarkWords
