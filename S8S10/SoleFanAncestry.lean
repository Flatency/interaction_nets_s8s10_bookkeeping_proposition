import S8S10.GroupedInitialFanDomain
import S8S10.ReferenceSource

namespace S8S10.PortOrigin.SoleFanAncestry

/-- A finite prefix in which no two fans meet at their principals. -/
def separate (past : List Frame) : Bool := past.all fun f => f.action.pairing.isNone

def Fan (a : Tag) : Prop := a = .dupPos ∨ a = .dupNeg

/-- On a live output fan, follow its surviving node or its unique participating
    fan. Node numbers locate occurrences within one presentation. The returned
    number is used only to look up a lexical fork in the original compilation. -/
def ancestor : List Frame → Nat → Option Nat
  | [], n => some n
  | f :: past, n =>
    if n < f.before.nextId then
      if n = f.positiveId ∨ n = f.negativeId then none else ancestor past n
    else if f.action.pairing.isSome then none
    else if f.action.positive = .dupPos then ancestor past f.positiveId
    else if f.action.negative = .dupNeg then ancestor past f.negativeId
    else none

private theorem birth_table (a b : Tag) (d : Bool) :
    (nativeRhs d a b).all (fun rhs => rhs.nodes.all fun (_,tag) =>
      !(tag == .dupPos || tag == .dupNeg) || (a == .dupPos || b == .dupNeg)) := by
  cases a <;> cases b <;> cases d <;> decide +kernel

private theorem parents (patch : nativeRhs d a b = some rhs)
    (mem : (slot,tag) ∈ rhs.nodes) (fan : Fan tag) : a = .dupPos ∨ b = .dupNeg := by
  have h := birth_table a b d
  rw [patch] at h
  have one := List.all_eq_true.mp h (slot,tag) mem
  rcases fan with rfl | rfl <;> simpa using one

private def Covered (initial : Net Tag) (r : RefState) : Prop :=
  ∀ n tag, (n,tag) ∈ r.net.nodes → Fan tag →
    ∃ i, ancestor r.past n = some i ∧ (i,.dupNeg) ∈ initial.nodes

private theorem transfer (edge : RefFire o s f u) (before : Covered g s)
    (single : f.action.pairing.isNone = true) : Covered g u := by
  cases edge with
  | @fire i j a b rhs active patch =>
    intro n tag live fan
    change (n,tag) ∈ s.net.nodes.filter _ ++ rhs.nodes.map _ at live
    rcases List.mem_append.mp live with kept | born
    · obtain ⟨mem,out⟩ := List.mem_filter.mp kept
      change (n != i && n != j) = true at out
      simp only [Bool.and_eq_true,bne_iff_ne] at out
      obtain ⟨k,prior,orig⟩ := before n tag mem fan
      exact ⟨k,by simpa [ancestor,frameOf,Net.lt_nextId_of_mem mem,out.1,out.2] using prior,orig⟩
    · obtain ⟨⟨slot,t⟩,mem,eq⟩ := List.mem_map.mp born
      cases eq
      have fresh : ¬ s.net.nextId + slot < s.net.nextId := by omega
      have side := parents patch mem fan
      by_cases left : a = .dupPos
      · obtain ⟨k,prior,orig⟩ := before i a active.2.1 (.inl left)
        have right : b ≠ .dupNeg := by rintro rfl; simp [frameOf,actionOf,left] at single
        exact ⟨k,by simpa [ancestor,frameOf,actionOf,fresh,left,right] using prior,orig⟩
      · have right := side.resolve_left left
        obtain ⟨k,prior,orig⟩ := before j b active.2.2.1 (.inr right)
        exact ⟨k,by simpa [ancestor,frameOf,actionOf,fresh,left,right] using prior,orig⟩

private theorem past_extends (edge : RefFire o s f u) : u.past = f :: s.past := by cases edge; rfl

private theorem along (path : Schedule.Steps (RefStep o) k s r) :
    separate r.past = true → separate s.past = true ∧ (Covered g s → Covered g r) := by
  induction path with
  | nil => exact fun h => ⟨h,id⟩
  | cons first _ ih =>
    obtain ⟨f,edge⟩ := first
    intro finish
    obtain ⟨pre,carry⟩ := ih finish
    rw [past_extends edge] at pre
    obtain ⟨single,rest⟩ := Bool.and_eq_true_iff.mp pre
    exact ⟨rest,fun covered => carry (transfer edge covered single)⟩

/-- Every live positive or negative fan in such a prefix descends from a
    specific original negative binder fork. No termination premise is needed. -/
theorem origin_of_steps (path : Schedule.Steps (RefStep o) k (refInit A t) r)
    (sep : separate r.past = true) (mem : (n,tag) ∈ r.net.nodes) (fan : Fan tag) :
    ∃ i, ancestor r.past n = some i ∧ (i,.dupNeg) ∈ (compileRoot A t).nodes := by
  apply (along path sep).2 _ n tag mem fan
  intro i a live either
  rcases either with rfl | rfl
  · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos A t i live)
  · exact ⟨i,rfl,live⟩

end S8S10.PortOrigin.SoleFanAncestry
