import S8S10.SourceMarkAddresses
import S8S10.SourceWordFactors
import S8S10.CopiedSourceBinder

namespace S8S10.PortOrigin.SourceMarkWords

open Source (Addr)
open Development (Marked Mark)
open RepeatedSource (markAt)
open FiniteSourceHistory (Reach initial addresses)

theorem address_mem (read : markAt s p = some m) : p ∈ addresses s := by
  induction p generalizing s with
  | nil => cases s <;> simp [addresses]
  | cons d ds ih =>
    cases s with
    | var => cases d <;> cases read
    | lam n b =>
      cases d <;> try contradiction
      exact .tail _ (List.mem_map_of_mem (f := (Branch.body :: ·)) (ih read))
    | app n f a =>
      cases d with
      | body => contradiction
      | fn => exact .tail _ (List.mem_append_left _ (List.mem_map_of_mem (f := (Branch.fn :: ·)) (ih read)))
      | arg => exact .tail _ (List.mem_append_right _ (List.mem_map_of_mem (f := (Branch.arg :: ·)) (ih read)))

/-- Search the earlier syntax tree for the occurrence with a complete word. -/
def address? (s : Marked) (w : Word) : Option Addr :=
  (addresses s).find? fun p => (markAt s p).map code == some w

theorem address_of_read (free : Free (words s)) (read : markAt s p = some m) :
    address? s (code m) = some p := by
  let test := fun p => (markAt s p).map code == some (code m)
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨p,address_mem read,by simp [test,read]⟩ :
      ((addresses s).find? test).isSome)
  have passed : test q = true := List.find?_some hq
  have value : (markAt s q).map code = some (code m) := beq_iff_eq.mp passed
  obtain ⟨n,node,eq⟩ := Option.map_eq_some_iff.mp value
  exact hq.trans (congrArg some (path_eq_of_prefix free node read (eq ▸ List.prefix_refl _)))

/-- A nonempty ordered list of source *positions* at a specified earlier
    state. A contraction inserts the use's origin before the argument's. -/
def origins (s : Marked) (w : Word) : Option (List Addr) := do
  let xs ← decode s w
  xs.mapM (address? s)

def wordsAt (s : Marked) (ps : List Addr) := ps.mapM (fun p => (markAt s p).map code)

/-- A valid later occurrence uniquely specifies a nonempty list of earlier
    words and actual positions. This holds even if the earlier state was
    itself produced by arbitrary prior beta steps on an open term. -/
theorem total (before : Reach (initial t) s) (after_ : Reach s u) (read : markAt u p = some m) :
    ∃ parts sites, parts ≠ [] ∧ parts.flatten = code m ∧ decode s (code m) = some parts ∧
      origins s (code m) = some sites ∧
      wordsAt s sites = some parts := by
  have free := preserves before (initial_free t)
  obtain ⟨parts,ne,mem,joined⟩ := factors after_ (word_mem read)
  have split : decode s (code m) = some parts := joined ▸ decode_flatten free mem
  have locate (xs : List Word) (ok : ∀ x ∈ xs, x ∈ words s) :
      ∃ sites, xs.mapM (address? s) = some sites ∧
        wordsAt s sites = some xs := by
    induction xs with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons x xs ih =>
      obtain ⟨q,a,node,rfl⟩ := exists_read_of_mem (ok x (.head _))
      obtain ⟨qs,hit,all⟩ := ih (fun y hy => ok y (.tail _ hy))
      exact ⟨q :: qs,by simp [List.mapM_cons,address_of_read free node,hit],
        by simp [wordsAt,List.mapM_cons,node,show qs.mapM (fun p => (markAt s p).map code) = some xs from all]⟩
  obtain ⟨sites,result,all⟩ := locate parts mem
  exact ⟨parts,sites,ne,joined,split,by simpa [origins,split] using result,all⟩

theorem unchanged (before : Reach (initial t) s) (atNode : markAt s p = some m) :
    origins s (code m) = some [p] := by
  have free := preserves before (initial_free t)
  have split := decode_flatten (xs := [code m]) free (by simpa using word_mem atNode)
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at split
  simp [origins,split,address_of_read free atNode]

/-- Two nodes in a later snapshot cannot have the same ordered sequence of
    earlier occurrences unless their current addresses also coincide. -/
theorem origins_collision_free (before : Reach (initial t) s) (after_ : Reach s u)
    (left : markAt u p = some m) (right : markAt u q = some n)
    (same : origins s (code m) = origins s (code n)) : p = q := by
  obtain ⟨xs,ps,_,leftWord,_,leftSites,le⟩ := total before after_ left
  obtain ⟨ys,qs,_,rightWord,_,rightSites,ri⟩ := total before after_ right
  obtain rfl := Option.some.inj (leftSites.symm.trans (same.trans rightSites))
  obtain rfl := Option.some.inj (le.symm.trans ri)
  have equal := leftWord.symm.trans rightWord
  exact path_eq_of_prefix (preserves after_ (preserves before (initial_free t))) left right
    (equal ▸ List.prefix_refl _)

/-- The use and argument are recovered from the new word alone once the
    earlier snapshot is fixed. Their addresses can be anywhere in it. -/
theorem inserted_origins (before : Reach (initial t) s)
    (use : markAt s p = some a) (obj : markAt s q = some b) :
    origins s (code (Lineage.inserted a b)) = some [p,q] := by
  have free := preserves before (initial_free t)
  have ok : ∀ w ∈ [code a,code b], w ∈ words s := by simpa using And.intro (word_mem use) (word_mem obj)
  have split := decode_flatten free ok
  have joined : [code a,code b].flatten = code (Lineage.inserted a b) := by simp [code,Lineage.inserted,List.append_assoc]
  rw [joined] at split
  simp [origins,split,address_of_read free use,address_of_read free obj]

end S8S10.PortOrigin.SourceMarkWords
