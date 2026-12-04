import S8S10.SourceHistorySearch
import S8S10.SourceExhaustion

namespace S8S10.PortOrigin.SourceHistoryCompatibility

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (firstEvent run)
open SourceHistorySearch (Emit Rows replay)

/-- Project the first window saved for this row by a fully legal script.
    In particular a later matching window cannot override a first mismatch. -/
def report (emit : Emit α) (view : Bool → α → β) (s : Marked) (xs : List Addr) (i : Bool) : Option β :=
  ((firstEvent (emit i) s xs).join).map (view i)

private def acceptsRows [DecidableEq β] (view : Bool → α → β) (wanted : Bool → β) (rows : Rows α) :=
  [false,true].all fun i => decide ((rows i).map (view i) = some (wanted i))

def search [DecidableEq β] (emit : Emit α) (view : Bool → α → β) (wanted : Bool → β)
    (fuel : Nat) (s : Marked) : Option (List Addr) :=
  SourceHistorySearch.findWhere (acceptsRows view wanted) emit fuel s (fun _ => none)

private theorem acceptsRows_iff [DecidableEq β] :
    acceptsRows view wanted rows = true ↔ ∀ i, (rows i).map (view i) = some (wanted i : β) := by
  simp [acceptsRows,Bool.forall_bool]

theorem legal_of_report (hit : report emit view s xs i = some w) : ∃ t, run s xs = some t := by
  obtain ⟨raw,found,_⟩ := Option.map_eq_some_iff.mp hit
  cases h : FiniteSourceHistory.log (emit i) s xs with
  | none => simp [firstEvent,h] at found
  | some obs =>
    exact Option.isSome_iff_exists.mp ((FiniteSourceHistory.log_legal _ _).symm.trans
      (show (FiniteSourceHistory.log _ _ _).isSome = true by rw [h]; rfl))

private theorem rows_report (legal : run s xs = some u) (emit : Emit α) (view : Bool → α → β) :
    ∃ rows, replay emit s (fun _ => none) xs = some rows ∧
      ∀ i, report emit view s xs i = (rows i).map (view i) := by
  obtain ⟨rows,rest,vals⟩ := SourceHistorySearch.replay_rows legal (fun _ => none) emit
  refine ⟨rows,rest,fun i => ?_⟩
  have eq : some (rows i) = firstEvent (emit i) s xs := by simpa using vals i
  simp [report,← eq]

theorem search_sound [DecidableEq β] (hit : search emit view wanted fuel s = some xs) :
    xs.length ≤ fuel ∧ ∀ i, report emit view s xs i = some (wanted i : β) := by
  obtain ⟨le,rows,h,ready⟩ := SourceHistorySearch.findWhere_sound hit
  obtain ⟨u,legal⟩ := SourceHistorySearch.replay_legal h
  obtain ⟨rs,found,vals⟩ := rows_report legal emit view
  cases h.symm.trans found
  exact ⟨le,fun i => (vals i).trans ((acceptsRows_iff.mp ready) i)⟩

theorem search_iff [DecidableEq β] :
    (search emit view wanted fuel s).isSome = true ↔
      ∃ xs, xs.length ≤ fuel ∧ ∀ i, report emit view s xs i = some (wanted i : β) := by
  constructor
  · intro yes
    obtain ⟨xs,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨xs,search_sound hit⟩
  · rintro ⟨xs,le,values⟩
    obtain ⟨u,legal⟩ := legal_of_report (values false)
    obtain ⟨rows,run_,vals⟩ := rows_report legal emit view
    exact SourceHistorySearch.findWhere_complete le run_ (acceptsRows_iff.mpr
      (fun i => (vals i).symm.trans (values i)))

/-- Extract the two proposed rows independently before searching a single
    legal source history for exactly those reports. -/
def merge [DecidableEq β] (emit : Emit α) (view : Bool → α → β) (s : Marked)
    (scripts : Bool → List Addr) (fuel : Nat) := do
  let lhs ← report emit view s (scripts false) false
  let rhs ← report emit view s (scripts true) true
  search emit view (fun i => if i then rhs else lhs) fuel s

def Joint (emit : Emit α) (view : Bool → α → β) (s : Marked) (scripts : Bool → List Addr)
    (xs : List Addr) : Prop :=
  ∀ i, ∃ w, report emit view s (scripts i) i = some w ∧ report emit view s xs i = some w

theorem merge_sound [DecidableEq β] (hit : merge emit view s scripts fuel = some xs) :
    xs.length ≤ fuel ∧ Joint emit (β := β) view s scripts xs := by
  obtain ⟨l,hl,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r,hr,found⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨len,both⟩ := search_sound found
  refine ⟨len,?_⟩
  intro i
  cases i with
  | false => exact ⟨l,hl,both false⟩
  | true => exact ⟨r,hr,both true⟩

theorem merge_iff [DecidableEq β] :
    (merge emit view s scripts fuel).isSome = true ↔
      ∃ xs, xs.length ≤ fuel ∧ Joint emit (β := β) view s scripts xs := by
  constructor
  · intro yes
    obtain ⟨xs,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨xs,merge_sound hit⟩
  · rintro ⟨xs,len,both⟩
    obtain ⟨l,hl,left⟩ := both false
    obtain ⟨r,hr,right⟩ := both true
    simp only [merge,hl,hr]
    exact search_iff.mpr ⟨xs,len,fun i => by cases i <;> assumption⟩

/-- A certified source depth makes failure conclusive for these particular
    observations. Without exhaustion, failure rules out shorter scripts only. -/
theorem search_exhausted [DecidableEq β]
    (exhausted : FiniteSourceHistory.check (fun _ => true) fuel s = true) :
    (search emit view wanted fuel s).isSome = true ↔
      ∃ xs, ∀ i, report emit view s xs i = some (wanted i : β) := by
  rw [search_iff]
  constructor
  · rintro ⟨xs,_,rows⟩
    exact ⟨xs,rows⟩
  · rintro ⟨xs,rows⟩
    obtain ⟨_,legal⟩ := legal_of_report (rows false)
    exact ⟨xs,SourceExhaustion.length_of_check exhausted legal,rows⟩

theorem merge_none_iff_of_exhausted [DecidableEq β]
    (exhausted : FiniteSourceHistory.check (fun _ => true) fuel s = true) :
    merge emit view s scripts fuel = none ↔ ¬ ∃ xs, Joint emit (β := β) view s scripts xs := by
  constructor
  · rintro no ⟨xs,joint⟩
    obtain ⟨_,_,row⟩ := joint false
    obtain ⟨_,legal⟩ := legal_of_report row
    have yes := merge_iff.mpr ⟨xs,SourceExhaustion.length_of_check exhausted legal,joint⟩
    simp [no] at yes
  · intro missing
    cases hit : merge emit view s scripts fuel with
    | none => rfl
    | some xs => exact (missing ⟨xs,(merge_sound hit).2⟩).elim

theorem report_kept (pre : run s xs = some t) (tail : run t ys = some u)
    (h : report emit view s xs i = some w) : report emit view s (xs ++ ys) i = some w := by
  obtain ⟨v,m,eq⟩ := Option.map_eq_some_iff.mp h
  have seen : firstEvent (emit i) s xs = some (some v) := by
    cases report_ : firstEvent (emit i) s xs with
    | none => simp [report_] at m
    | some out => simpa [report_] using m
  simp [report,FiniteSourceHistory.firstEvent_kept pre tail seen,eq]

end S8S10.PortOrigin.SourceHistoryCompatibility
