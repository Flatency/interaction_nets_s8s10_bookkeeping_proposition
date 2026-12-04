import S8S10.SourceVariableHistory

namespace S8S10.PortOrigin.HistoryPortAgreement

open Source (Addr subtermAt binderAt)
open Development (Mark Marked)
open SourceVariableHistory (History Realized)
open FiniteSourceHistory (initial run)
open VariablePortReference (owner Ports observe?)

/-- Enumerate the possible boundaries of the outermost copy operation.
    Each use contributes its own prior copies followed by its source address. -/
def splits (seen : List Addr) : List Addr → List (Mark × List Addr)
  | [] => []
  | a :: rest => (⟨a,seen⟩,rest) :: splits (seen ++ [a]) rest

theorem split_at (seen pre : List Addr) (a : Addr) (rest : List Addr) :
    (⟨a,seen ++ pre⟩,rest) ∈ splits seen (pre ++ a :: rest) := by
  induction pre generalizing seen with
  | nil => simp [splits]
  | cons b bs ih => exact .tail _ (by simpa [List.append_assoc] using ih (seen ++ [b]))

theorem from_split (hit : (m,rest) ∈ splits seen xs) :
    ∃ pre, xs = pre ++ m.origin :: rest ∧ m.copies = seen ++ pre := by
  induction xs generalizing seen with
  | nil => cases hit
  | cons a xs ih =>
    rcases List.mem_cons.mp hit with eq | inTail
    · cases eq; exact ⟨[],rfl,by simp⟩
    · obtain ⟨p,rfl,h⟩ := ih inTail
      exact ⟨a::p,rfl,by simpa [List.append_assoc] using h⟩

def parses (p : Addr) : Nat → List Addr → List History
  | _,[] => [.source p]
  | 0,_ :: _ => []
  | n+1,a :: rest => (splits [] (a::rest)).flatMap fun (m,tail) => (parses p n tail).map (.copy m)

private theorem parse_sound (hit : h ∈ parses p n xs) : h.variable = ⟨p,xs⟩ := by
  induction n generalizing xs h with
  | zero => cases xs <;> simp_all [parses,History.variable]
  | succ n ih =>
    cases xs with
    | nil => simpa [parses] using congrArg History.variable (List.mem_singleton.mp hit)
    | cons a xs =>
      obtain ⟨⟨m,tail⟩,split_,mem⟩ := List.mem_flatMap.mp hit
      obtain ⟨old,prior,rfl⟩ := List.mem_map.mp mem
      obtain ⟨pre,eq,cp⟩ := from_split split_
      simp only [List.nil_append] at cp
      simp [History.variable,ih prior,Lineage.inserted,cp,eq,List.append_assoc]

private theorem parse_complete (h : History) (n : Nat) (enough : h.variable.copies.length ≤ n) :
    h ∈ parses h.variable.origin n h.variable.copies := by
  induction h generalizing n with
  | source p => cases n <;> simp [History.variable,parses]
  | copy m h ih =>
    have len : m.copies.length + 1 + h.variable.copies.length ≤ n := by
      simp only [History.variable,Lineage.inserted,List.length_append,List.length_singleton] at enough
      omega
    cases n with
    | zero => omega
    | succ n =>
      have parts := split_at [] m.copies m.origin h.variable.copies
      simp only [List.nil_append] at parts
      have neq : m.copies ++ m.origin :: h.variable.copies ≠ [] := by simp
      change History.copy m h ∈ parses h.variable.origin (n+1) ((m.copies ++ [m.origin]) ++ h.variable.copies)
      rw [List.append_assoc]
      change History.copy m h ∈ parses h.variable.origin (n+1) (m.copies ++ m.origin :: h.variable.copies)
      generalize eq : m.copies ++ m.origin :: h.variable.copies = xs at parts neq ⊢
      cases xs with
      | nil => contradiction
      | cons a xs =>
        apply List.mem_flatMap.mpr
        refine ⟨(m,h.variable.copies),?_,List.mem_map.mpr ⟨h,ih n (by omega),rfl⟩⟩
        simpa [eq] using parts

def alternatives (x : Mark) := parses x.origin x.copies.length x.copies

theorem mem_alternatives : h ∈ alternatives x ↔ h.variable = x := by
  constructor
  · exact fun hit => parse_sound hit
  · rintro rfl; exact parse_complete h _ (Nat.le_refl _)

def candidates (t : Term) (x : Mark) := (alternatives x).filterMap (History.binding t)

theorem member (ct : t.Closed) (ran : run (initial t) xs = some s) (edge : owner s x = some b) :
    b ∈ candidates t x := by
  obtain ⟨v,a,atX,_,lex⟩ := (VariablePortReference.owner_iff ran).mp edge
  obtain ⟨body,p,rfl,atLam,leaf⟩ := LexicalSubterm.binder_iff.mp lex
  have var_ : subtermAt s.erase (a ++ .body :: p) = some (.var (p.count .body)) := (LampingProjection.descend atLam _).trans leaf
  obtain ⟨h,real,rfl⟩ := SourceVariableHistory.complete ran (VariableCopyBirth.var_iff.mpr ⟨_,_,atX,var_⟩)
  obtain ⟨actual,value,found⟩ := real.sound ct
  cases Option.some.inj (found.symm.trans edge)
  exact List.mem_filterMap.mpr ⟨h,mem_alternatives.mpr rfl,value⟩

/-- A sufficient finite check. All syntactic parses may vote. An infeasible
    parse may force rejection; different candidates do not imply ambiguity. -/
def unique? (t : Term) (x : Mark) : Option Mark := do
  let choices := candidates t x
  let b ← choices.head?
  guard (choices.all fun a => a == b)
  return b

theorem of_unique (ct : t.Closed) (ran : run (initial t) xs = some s) (hit : unique? t x = some b)
    (has : (owner s x).isSome = true) : owner s x = some b := by
  obtain ⟨a,edge⟩ := Option.isSome_iff_exists.mp has
  have mem := member ct ran edge
  unfold unique? at hit
  obtain ⟨z,_,h⟩ := Option.bind_eq_some_iff.mp hit
  change (guard ((candidates t x).all fun a => a == z) >>= fun _ => some z) = some b at h
  cases test : (candidates t x).all fun a => a == z with
  | false => simp [test,guard] at h; contradiction
  | true =>
    obtain rfl : z = b := by simpa [test,guard] using h
    exact edge.trans (congrArg some (beq_iff_eq.mp (List.all_eq_true.mp test a mem)))

/-- This checks no source histories or normal forms. Two successful observations
    may be first exposures on incomparable runs with no common live checkpoint. -/
theorem observed_agree (ct : t.Closed)
    (check : ∀ x ∈ p.all, (unique? t x).isSome = true)
    (l : run (initial t) xs = some s) (r : run (initial t) ys = some u)
    (one : observe? p s = some a) (two : observe? p u = some b) : a = b := by
  apply Option.some.inj
  rw [← one,← two]
  apply SurvivingMarkedWires.observe_congr
  intro x mem
  obtain ⟨z,hit⟩ := Option.isSome_iff_exists.mp (check x mem)
  exact (of_unique ct l hit ((VariablePortReference.observed one).1 x mem)).trans
    (of_unique ct r hit ((VariablePortReference.observed two).1 x mem)).symm

theorem one_copy (t : Term) (x u : Addr) :
    unique? t ⟨x,[u]⟩ = ((binderAt t x).map (fun a => SourceCopyOwner.copiedOwner ⟨u,[]⟩ ⟨a,[]⟩)) := by
  cases h : binderAt t x <;>
    simp [unique?,candidates,alternatives,parses,splits,History.binding,h,guard]

end S8S10.PortOrigin.HistoryPortAgreement
