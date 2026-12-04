import S8S10.FanBindingPrefix

namespace S8S10.PortOrigin.FanJointWitness

open Development (Mark Marked)
open Source (Addr)
open FiniteSourceHistory (initial run findScript Reach reach_of_run)

abbrev Cells := Bool → Bool → Option (List (Mark × Mark))

/-- The same producer descriptions used by the prefix probe, retaining the
    ordered lists at their four physical coordinates. -/
def cells (r : RefState) (p n : Nat) : Marked → Cells :=
  match DynamicBinderMeeting.locate r p n with
  | some d => d.cell
  | none => match FrozenFanContact.locate r p n with
    | some d => d.cell
    | none => fun _ _ _ => none

theorem select_cells : BindingChoice.select (cells r p n s) = FanBindingPrefix.probe r p n s := by
  cases h : DynamicBinderMeeting.locate r p n with
  | some d => simp [cells,FanBindingPrefix.probe,h]
  | none =>
    cases f : FrozenFanContact.locate r p n <;> simp [cells,FanBindingPrefix.probe,h,f]
    decide

theorem dynamic_value {d : DynamicBinderContact.Description} (legal : Reach (initial t) s)
    (hit : d.cell s i j = some ws) : ws = [DynamicBinderContact.ports d.target d.rows d.cols i j] := by
  obtain ⟨c,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨u,fire,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨w,wire,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  rw [((DynamicBinderContact.wire_iff legal c fire).mp wire).1]

/-- Two successful reads of a coordinate agree even if the surrounding
    three cells were unavailable in either marked snapshot. -/
theorem cell_agrees (first : Reach (initial t) s) (second : Reach (initial t) u)
    (a : cells r p n s i j = some xs) (b : cells r p n u i j = some ys) : xs = ys := by
  cases h : DynamicBinderMeeting.locate r p n with
  | some d =>
    simp only [cells,h] at a b
    exact (dynamic_value first a).trans (dynamic_value second b).symm
  | none =>
    cases f : FrozenFanContact.locate r p n with
    | none => simp [cells,h,f] at a
    | some d =>
      simp only [cells,h,f] at a b
      exact (FrozenFanContact.cell_value a).trans (FrozenFanContact.cell_value b).symm

/-- An absent report imposes no constraint. A present empty list imposes the
    same exact equality as any other reported ordered list. -/
def Fits (report actual : Cells) : Prop :=
  ∀ i j, report i j = none ∨ report i j = actual i j

private instance (report actual : Cells) : Decidable (Fits report actual) := by
  unfold Fits
  infer_instance

theorem Fits.eq_of_total (fits : Fits report actual) (total : ∀ i j, (report i j).isSome = true) :
    report = actual := by
  funext i j
  exact (fits i j).resolve_left fun absent => by simpa [absent] using total i j

def Provided (t : Term) (read : Marked → Cells) (report : Cells) : Prop :=
  ∀ i j ws, report i j = some ws →
    ∃ moves s, run (initial t) moves = some s ∧ read s i j = some ws

/-- Each coordinate may use its own script. Illegal scripts and failed
    coordinate reads supply no report for that coordinate. -/
def splitReport (t : Term) (read : Marked → Cells) (scripts : Bool → Bool → List Addr) : Cells :=
  fun i j => (run (initial t) (scripts i j)).bind (fun s => read s i j)

theorem split_provided (t : Term) (read : Marked → Cells) (scripts : Bool → Bool → List Addr) :
    Provided t read (splitReport t read scripts) := by
  intro i j ws hit
  obtain ⟨s,legal,cell⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨scripts i j,s,legal,cell⟩

theorem fits_witness (src : r.source? = some t) (provided : Provided t (cells r p n) report)
    (legal : run (initial t) moves = some s) (witness : FanBindingSearch.Witness r p n moves b) :
    Fits report (cells r p n s) := by
  have selected := select_cells.trans ((FanBindingPrefix.probe_iff src legal).mpr witness)
  have full := ((BindingChoice.select_eq_some_iff ..).mp selected).1
  intro i j
  cases row : report i j with
  | none => exact .inl rfl
  | some xs =>
    obtain ⟨_,v,path,hit⟩ := provided i j xs row
    obtain ⟨ys,other⟩ := Option.isSome_iff_exists.mp (full i j)
    exact .inr ((congrArg some (cell_agrees (reach_of_run path) (reach_of_run legal) hit other)).trans other.symm)

def check (report actual : Cells) : Option Bool :=
  if Fits report actual then BindingChoice.select actual else none

theorem check_iff : check report actual = some b ↔ Fits report actual ∧ BindingChoice.select actual = some b := by
  by_cases h : Fits report actual <;> simp [check,h]

/-- Every old full script is still a witness with any source-provided split
    report, including cells read outside the script or beyond its length. -/
theorem checked_iff_witness (src : r.source? = some t) (provided : Provided t (cells r p n) report)
    (legal : run (initial t) moves = some s) :
    check report (cells r p n s) = some b ↔ FanBindingSearch.Witness r p n moves b := by
  rw [check_iff,select_cells,FanBindingPrefix.probe_iff src legal]
  exact ⟨And.right,fun w => ⟨fits_witness src provided legal w,w⟩⟩

structure Result where
  moves : List Addr
  snapshot : Marked
  choice : Bool

/-- After the principal descriptions have been decoded, search only marked
    source terms. Return the script and its common four-cell snapshot. -/
def search (read : Marked → Cells) (report : Cells) (fuel : Nat) (start : Marked) : Option Result := do
  let moves ← findScript (fun s => (check report (read s)).isSome) fuel start
  let s ← run start moves
  return ⟨moves,s,← check report (read s)⟩

variable {read : Marked → Cells} {start : Marked}

theorem search_sound (hit : search read report fuel start = some result) :
    result.moves.length ≤ fuel ∧ run start result.moves = some result.snapshot ∧
      Fits report (read result.snapshot) ∧ BindingChoice.select (read result.snapshot) = some result.choice := by
  obtain ⟨ms,found,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨s,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b,pick,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨(FiniteSourceHistory.findScript_sound found).1,path,check_iff.mp pick⟩

theorem search_complete (len : moves.length ≤ fuel) (path : run start moves = some s)
    (hit : check report (read s) = some b) : (search read report fuel start).isSome = true := by
  let test := fun u => (check report (read u)).isSome
  obtain ⟨ms,found⟩ := Option.isSome_iff_exists.mp
    (FiniteSourceHistory.findScript_complete (test := test) len path (by simp [test,hit]))
  obtain ⟨_,u,legal,yes⟩ := FiniteSourceHistory.findScript_sound found
  obtain ⟨c,pick⟩ := Option.isSome_iff_exists.mp yes
  change ((findScript test fuel start).bind _).isSome = true
  simp [found,legal,pick]

theorem search_zero : search read report 0 s =
    (check report (read s)).map (fun b => ⟨[],s,b⟩) := by
  cases h : check report (read s) <;> simp [search,findScript,h,run]

/-- For these causal descriptions, matching every independently provided
    row costs exactly the same source budget as the original joint answer. -/
theorem answer_eq (src : r.source? = some t) (provided : Provided t (cells r p n) report) :
    (search (cells r p n) report fuel (initial t)).map Result.choice = FanBindingSearch.answer r p n fuel := by
  cases result : search (cells r p n) report fuel (initial t) with
  | some w =>
    obtain ⟨len,path,_,selected⟩ := search_sound result
    have witness := (FanBindingPrefix.probe_iff src path).mp (select_cells ▸ selected)
    exact (FanBindingSearch.answer_iff.mpr ⟨w.moves,len,witness⟩).symm
  | none =>
    cases ans : FanBindingSearch.answer r p n fuel with
    | none => rfl
    | some b =>
      obtain ⟨moves,len,w⟩ := FanBindingSearch.answer_iff.mp ans
      obtain ⟨s,legal,_⟩ := (FanBindingSearch.witness_iff src).mp w
      have existsResult := search_complete len legal ((checked_iff_witness src provided legal).mpr w)
      simp [result] at existsResult

/-- With one submitted script per coordinate the reporting premise is
    discharged by replay, independently of the budget for the joint search. -/
theorem split_answer_eq (src : r.source? = some t) (scripts : Bool → Bool → List Addr) :
    (search (cells r p n) (splitReport t (cells r p n) scripts) fuel (initial t)).map Result.choice =
      FanBindingSearch.answer r p n fuel :=
  answer_eq src (split_provided t (cells r p n) scripts)

end S8S10.PortOrigin.FanJointWitness
