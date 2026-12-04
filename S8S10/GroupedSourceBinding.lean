import S8S10.SourceWindowEvidence

namespace S8S10.PortOrigin.SourceWindowBinding

open Development (Marked)
open Lineage (Port)

/-- Keep every witness and propagate an undefined component read. -/
private def gather (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | x :: xs => do return (← f x) ++ (← gather f xs)

private theorem gather_mem {f : α → Option (List β)} (h : gather f xs = some ws) :
    w ∈ ws ↔ ∃ x ∈ xs, ∃ us, f x = some us ∧ w ∈ us := by
  induction xs generalizing ws with
  | nil => cases h; simp
  | cons x xs ih =>
    obtain ⟨left,hl,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨right,hr,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [List.mem_append,ih hr]
    constructor
    · rintro (found | ⟨y,inside,us,eq,mem⟩)
      · exact ⟨x,by simp,left,hl,found⟩
      · exact ⟨y,List.mem_cons_of_mem _ inside,us,eq,mem⟩
    · rintro ⟨y,inside,us,fy,mem⟩
      rcases List.mem_cons.mp inside with rfl | inTail
      · cases Option.some.inj (hl.symm.trans fy)
        exact .inl mem
      · exact .inr ⟨y,inTail,us,fy,mem⟩

private theorem gather_present {xs : List α} {f : α → Option (List β)} {z : List β}
    (hg : gather f xs = some z) : ∀ x ∈ xs, ∃ u, f x = some u := by
  induction xs generalizing z with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨u,ha,rest⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨tail,ht,_⟩ := Option.bind_eq_some_iff.mp rest
    intro x hx
    rcases List.mem_cons.mp hx with rfl | inside
    · exact ⟨u,ha⟩
    · exact ih ht x inside

/-- A physical branch can represent a whole group of source requests. Read
    every pair of members against the same saved history, in branch order.
    Missing branches and undefined component reads propagate to the result. -/
def readGroups (source : Term) (windows : List Marked) (positive negative : List Port) : Option (List Wire) := do
  guard (!positive.isEmpty && !negative.isEmpty)
  gather (fun p => gather (fun n => read source (some windows) (some p) (some n)) negative) positive

private theorem gather_total {f : α → Option (List β)} (ok : ∀ x ∈ xs, ∃ v, f x = some v) :
    ∃ ws, gather f xs = some ws := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨v,found⟩ := ok x (by simp)
    obtain ⟨vs,rest⟩ := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    exact ⟨v ++ vs,by simp [gather,found,rest]⟩

theorem readGroups_defined (hp : pos ≠ []) (hn : neg ≠ [])
    (ok : ∀ p ∈ pos, ∀ n ∈ neg, ∃ ws, read source (some windows) (some p) (some n) = some ws) :
    ∃ ws, readGroups source windows pos neg = some ws := by
  have pp : pos.isEmpty = false := by cases pos <;> simp_all
  have nn : neg.isEmpty = false := by cases neg <;> simp_all
  simp only [readGroups,pp,nn,Bool.not_false,Bool.and_self,guard,if_true,pure_bind]
  exact gather_total fun p pMem => gather_total (ok p pMem)

theorem readGroups_singleton (source : Term) (windows : List Marked) (p n : Port) :
    readGroups source windows [p] [n] = read source (some windows) (some p) (some n) := by
  cases h : read source (some windows) (some p) (some n) <;> simp [readGroups,gather,h,guard]

theorem readGroups_mem (seen : readGroups source windows pos neg = some wires) :
    w ∈ wires ↔ ∃ p ∈ pos, ∃ n ∈ neg, ∃ ws, read source (some windows) (some p) (some n) = some ws ∧ w ∈ ws := by
  unfold readGroups at seen
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp seen
  rw [gather_mem ok]
  constructor
  · rintro ⟨p,hp,us,h,hw⟩
    exact ⟨p,hp,(gather_mem h).mp hw⟩
  · rintro ⟨p,hp,found⟩
    obtain ⟨us,h⟩ := gather_present ok p hp
    exact ⟨p,hp,us,h,(gather_mem h).mpr found⟩

theorem Recorded.groupWitness (log : Recorded source moves windows)
    (seen : readGroups source windows pos neg = some wires) (member : w ∈ wires) :
    ∃ front p tail before after atPath part,
      moves = front ++ p :: tail ∧ FiniteSourceHistory.run (Development.run source []) front = some before ∧
      FiniteSourceHistory.step before p = some after ∧ RepeatedLocalHistory.subtree after atPath = some part ∧
      Source.binderAt part.erase w.occurrence = some w.binder ∧ RepeatedSource.markAt part [] = some w.root := by
  obtain ⟨_,_,_,_,_,found,mem⟩ := (readGroups_mem seen).mp member
  exact log.witness found mem

theorem group_lexical (seen : readGroups source windows pos neg = some wires) (member : w ∈ wires) :
    ∃ part ∈ windows, Source.binderAt part.erase w.occurrence = some w.binder ∧
      RepeatedSource.markAt part [] = some w.root := by
  obtain ⟨_,_,_,_,_,found,mem⟩ := (readGroups_mem seen).mp member
  exact read_lexical found mem

end S8S10.PortOrigin.SourceWindowBinding
