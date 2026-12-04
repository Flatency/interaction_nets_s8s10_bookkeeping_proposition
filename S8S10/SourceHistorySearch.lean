import S8S10.SourceHistoryPrefix

namespace S8S10.PortOrigin.SourceHistorySearch

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (step run firstEvent addresses)

/-- The two rows can first become visible at different source steps. Only
    the earliest successful observation in each row is carried forward. -/
abbrev Emit (α : Type) := Bool → Marked → Addr → Marked → Option α
abbrev Rows (α : Type) := Bool → Option α

def advance (emit : Emit α) (rows : Rows α) (s : Marked) (p : Addr) (u : Marked) : Rows α :=
  fun i => rows i <|> emit i s p u

def replay (emit : Emit α) : Marked → Rows α → List Addr → Option (Rows α)
  | _, rows, [] => some rows
  | s, rows, p :: ps => do
      let u ← step s p
      replay emit u (advance emit rows s p u) ps

private theorem first_cons (fire : step s p = some u)
    (legal : run u ps = some v) :
    firstEvent obs s (p :: ps) = (firstEvent obs u ps).map (fun a => obs s p u <|> a) := by
  obtain ⟨bs,h⟩ := Option.isSome_iff_exists.mp ((FiniteSourceHistory.log_legal (emit := obs) ps u).trans (by simp [legal]))
  cases e : obs s p u <;> simp [firstEvent,FiniteSourceHistory.log,fire,h,e]

theorem replay_legal (h : replay emit s rows xs = some out) : ∃ u, run s xs = some u := by
  induction xs generalizing s rows with
  | nil => exact ⟨_,rfl⟩
  | cons p ps ih =>
    obtain ⟨u,fire,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv⟩ := ih tail
    exact ⟨v,by simp [run,fire,hv]⟩

/-- A cursor and the original whole-script observation report exactly the
    same windows, including their terms and the addresses at their births. -/
theorem replay_rows (legal : run s ps = some u) (rows : Rows α) (emit : Emit α) :
    ∃ out, replay emit s rows ps = some out ∧
      ∀ i, some (out i) = (firstEvent (emit i) s ps).map (fun hit => rows i <|> hit) := by
  induction ps generalizing s rows with
  | nil => exact ⟨rows,rfl,fun i => by cases rows i <;> rfl⟩
  | cons p ps ih =>
    obtain ⟨v,fire,tail⟩ := Option.bind_eq_some_iff.mp legal
    obtain ⟨out,h,vals⟩ := ih tail (advance emit rows s p v)
    refine ⟨out,by simp [replay,fire,h],?_⟩
    intro i
    rw [first_cons fire tail,vals i]
    cases firstEvent (emit i) v ps <;> cases a : rows i <;>
      cases b : emit i s p v <;> simp [advance,a,b]

def ready (rows : Rows α) := (rows false).isSome && (rows true).isSome

/-- Search along actual beta edges. Copying the accumulator at the branch
    point prevents combining rows from incompatible source developments. -/
def findWhere (accept : Rows α → Bool) (emit : Emit α) : Nat → Marked → Rows α → Option (List Addr)
  | 0, _, rows => if accept rows then some [] else none
  | fuel+1, s, rows => if accept rows then some [] else
      (addresses s).findSome? fun p => do
        let u ← step s p
        return p :: (← findWhere accept emit fuel u (advance emit rows s p u))

theorem findWhere_sound (hit : findWhere accept emit fuel s rows = some moves) :
    moves.length ≤ fuel ∧ ∃ out, replay emit s rows moves = some out ∧ accept out = true := by
  induction fuel generalizing s rows moves with
  | zero =>
    unfold findWhere at hit
    split at hit <;> cases hit
    exact ⟨by simp,_,rfl,by assumption⟩
  | succ n ih =>
    unfold findWhere at hit
    split at hit
    · cases hit
      exact ⟨by simp,_,rfl,by assumption⟩
    · obtain ⟨p,_,branch⟩ := List.exists_of_findSome?_eq_some hit
      obtain ⟨v,fire,branch⟩ := Option.bind_eq_some_iff.mp branch
      obtain ⟨ps,h,eq⟩ := Option.bind_eq_some_iff.mp branch
      cases eq
      obtain ⟨le,out,tail,both⟩ := ih h
      exact ⟨Nat.succ_le_succ le,out,by simp [replay,fire,tail],both⟩

theorem findWhere_complete (le : moves.length ≤ fuel) (h : replay emit s rows moves = some out)
    (ok : accept out = true) : (findWhere accept emit fuel s rows).isSome = true := by
  induction moves generalizing s rows fuel with
  | nil => cases h; cases fuel <;> simp [findWhere,ok]
  | cons p ps ih =>
    cases fuel with
    | zero => simp at le
    | succ n =>
      unfold findWhere
      split
      · rfl
      · obtain ⟨v,fire,tail⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨xs,found⟩ := Option.isSome_iff_exists.mp (ih (Nat.le_of_succ_le_succ le) tail)
        have mem := (List.mem_filter.mp (FiniteSourceHistory.mem_redexAddresses.mpr ⟨v,fire⟩)).1
        exact List.findSome?_isSome_iff.mpr ⟨p,mem,by simp [fire,found]⟩

abbrev find (emit : Emit α) := findWhere ready emit

theorem find_sound (hit : find emit fuel s rows = some moves) :
    moves.length ≤ fuel ∧ ∃ out, replay emit s rows moves = some out ∧ ready out = true :=
  findWhere_sound hit

theorem find_complete (le : moves.length ≤ fuel) (h : replay emit s rows moves = some out)
    (ok : ready out = true) : (find emit fuel s rows).isSome = true :=
  findWhere_complete le h ok

def search (emit : Emit α) (fuel : Nat) (s : Marked) := find emit fuel s (fun _ => none)

def Exposes (emit : Emit α) (s : Marked) (xs : List Addr) :=
  ∀ i, ∃ w, firstEvent (emit i) s xs = some (some w)

theorem search_sound (hit : search emit fuel s = some xs) : xs.length ≤ fuel ∧ Exposes emit s xs := by
  obtain ⟨le,out,rep,ok⟩ := find_sound hit
  obtain ⟨u,leg⟩ := replay_legal rep
  obtain ⟨out',rep',vals⟩ := replay_rows leg (fun _ => none) emit
  cases rep.symm.trans rep'
  refine ⟨le,fun i => ?_⟩
  have h : (out i).isSome := by
    cases i with
    | false => exact (Bool.and_eq_true_iff.mp ok).1
    | true => exact (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp h
  exact ⟨w,by simpa [hw] using (vals i).symm⟩

theorem search_iff : (search emit fuel s).isSome = true ↔
    ∃ xs, xs.length ≤ fuel ∧ Exposes emit s xs := by
  constructor
  · intro yes
    obtain ⟨xs,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨xs,search_sound hit⟩
  · rintro ⟨xs,le,seen⟩
    obtain ⟨_,one⟩ := seen false
    obtain ⟨entries,logged,_⟩ := Option.map_eq_some_iff.mp one
    obtain ⟨u,leg⟩ := Option.isSome_iff_exists.mp ((FiniteSourceHistory.log_legal _ _).symm.trans
      (show (FiniteSourceHistory.log _ s xs).isSome = true by rw [logged]; rfl))
    obtain ⟨out,h,vals⟩ := replay_rows leg (fun _ => none) emit
    have both (i : Bool) : (out i).isSome = true := by
      obtain ⟨w,hw⟩ := seen i
      have eq : out i = some w := by simpa [hw] using vals i
      simp [eq]
    exact find_complete le h (by simp [ready,both])

end S8S10.PortOrigin.SourceHistorySearch
