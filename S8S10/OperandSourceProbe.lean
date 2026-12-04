import S8S10.GroupedOperandCoverage
import S8S10.OperandFocus

namespace S8S10.PortOrigin.OperandSourceProbe

open Source (Addr subtermAt binderAt)
open PropagatedSocket (Socket socket)
open GroupedOperandCoverage (Focused FunctionUse SourceSite)

/-- Once the producer chains identify the cut, read one object coordinate
    on each principal and the lexical owner of the first positive use. -/
private def check (t : Term) (cut : Addr) (left right : Socket) : Bool :=
  match subtermAt t cut, left.focus with
  | some (.app (.lam _) (.lam g)), [obj] =>
    let stem := cut ++ [.arg,.body]
    let inside := obj.drop stem.length
    right.focus == [obj] && obj == stem ++ inside &&
      subtermAt g inside == some (.var (inside.count .body)) &&
      left.uses.head?.bind (binderAt t) == some (cut ++ [.fn])
  | _,_ => false

def find (r : RefState) (p n : Nat) : Option Addr := do
  let cut ← OperandRequestHistory.anchor r p n
  let t ← r.source?
  let l ← socket r p .dupPos false
  let z ← socket r n .dupNeg false
  guard (check t cut l z)
  return cut

private theorem check_iff :
    check t cut l z = true ↔ ∃ f g inside,
      subtermAt t cut = some (.app (.lam f) (.lam g)) ∧
      subtermAt g inside = some (.var (inside.count .body)) ∧
      l.focus = [(cut ++ [.arg,.body]) ++ inside] ∧ z.focus = l.focus ∧
      l.uses.head?.bind (binderAt t) = some (cut ++ [.fn]) := by
  constructor
  · intro hit
    unfold check at hit
    split at hit <;> try contradiction
    rename_i f g obj red focus
    simp only [Bool.and_eq_true,beq_iff_eq] at hit
    obtain ⟨⟨⟨other,eq⟩,leaf⟩,owner⟩ := hit
    exact ⟨f,g,_,red,leaf,focus.trans (congrArg (fun x => [x]) eq),other.trans focus.symm,owner⟩
  · rintro ⟨f,g,inside,red,leaf,focus,other,owner⟩
    simp [check,red,other,focus,owner,leaf]

private theorem checked (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (a : OperandRequestHistory.anchor r p n = some cut)
    (hl : socket r p .dupPos false = some l) (hz : socket r n .dupNeg false = some z) :
    check t cut l z = true ↔ SourceSite t r p n cut := by
  rw [check_iff]
  constructor
  · rintro ⟨f,g,inside,red,leaf,left,right,head⟩
    obtain ⟨u,first,bound⟩ := Option.bind_eq_some_iff.mp head
    have pos : (socket r p .dupPos false).map Socket.focus = some [cut ++ .arg :: .body :: inside] := by
      simp [hl,left,List.append_assoc]
    have neg : (socket r n .dupNeg false).map Socket.focus = some [cut ++ .arg :: .body :: inside] := by
      simp [hz,right,left,List.append_assoc]
    exact ⟨f,g,inside,red,leaf,fun b => ⟨OperandFocus.socket_focus pos b,OperandFocus.socket_focus neg b⟩,
      l,u,hl,List.mem_of_head? first,bound⟩
  · rintro ⟨f,g,inside,red,leaf,focus,s,u,read,mem,owner⟩
    obtain rfl : l = s := Option.some.inj (hl.symm.trans read)
    obtain ⟨own,_,groups,_⟩ := OperandRequestHistory.anchor_partition ct pre a
    obtain ⟨pop,binders⟩ := groups false l (Or.inl hl)
    have same := Option.some.inj ((binders u mem).symm.trans owner)
    have h : l.uses ≠ [] := by rintro empty; simp [empty] at pop
    obtain ⟨v,first⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr h)
    have left := (focus false).1
    have right := (focus false).2
    simp only [hl,hz,Option.map_some,Option.some.injEq] at left right
    refine ⟨f,g,inside,red,leaf,by simpa [List.append_assoc] using left,right.trans left.symm,?_⟩
    rw [first,Option.bind_some,binders v (List.mem_of_head? first),same]

/-- This smaller proof-side lookup has exactly the same successes and
    failures as the full four-port source window on every reachable input. -/
theorem find_eq (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    find r p n = ForkOperandReplay.locate r p n := by
  apply Option.ext
  intro cut
  rw [GroupedOperandCoverage.locate_iff ct pre]
  constructor
  · intro hit
    obtain ⟨c,a,hit⟩ := Option.bind_eq_some_iff.mp hit
    simp only [RefState.source_of_steps ct pre,Option.bind_eq_bind,Option.bind_some] at hit
    obtain ⟨l,hl,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨z,hz,hit⟩ := Option.bind_eq_some_iff.mp hit
    by_cases ok : check t c l z = true
    · obtain rfl : c = cut := by simpa [ok,guard] using hit
      exact ⟨a,(checked ct pre a hl hz).mp ok⟩
    · simp [ok,guard,failure] at hit
  · rintro ⟨a,site⟩
    obtain ⟨f,g,inside,red,leaf,focus,owner⟩ := site
    obtain ⟨l,hl,_⟩ := Option.map_eq_some_iff.mp (focus false).1
    obtain ⟨z,hz,_⟩ := Option.map_eq_some_iff.mp (focus false).2
    have ok := (checked ct pre a hl hz).mpr ⟨f,g,inside,red,leaf,focus,owner⟩
    simp [find,a,RefState.source_of_steps ct pre,hl,hz,ok,guard]

end S8S10.PortOrigin.OperandSourceProbe
