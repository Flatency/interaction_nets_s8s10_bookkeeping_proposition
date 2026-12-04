import S8S10.CommRowSourceHistory

namespace S8S10.PortOrigin.CommHistorySearch

open Source (Addr)
open Development (Marked)
open CompletePortLamping (Ports PortMap ports table lexical)
open FiniteSourceHistory (initial run)
open CommPortBindings (row column)
open CommRowSourceHistory (Producer rowIndex columnIndex full event afterRow atColumn Reads)

private def rowParent : Producer → Option (Producer × Producer × Bool)
  | .input _ => none
  | .output a k p n => (BilateralPortGeometry.row a k).map (fun i => (p,n,i))

private def columnParent : Producer → Option (Producer × Producer × Bool)
  | .input _ => none
  | .output a k p n => (GroupedResidualPins.commPort a k).map (fun j => (p,n,j))

private theorem row_some : rowParent tr = some (p,n,i) ↔ tr = row p n i := by
  cases tr with
  | input => simp [rowParent,row]
  | output a k l r =>
    cases i <;> simp [rowParent,row,Option.map_eq_some_iff,BilateralPortGeometry.row_iff,and_assoc]

private theorem col_some : columnParent tr = some (p,n,j) ↔ tr = column p n j := by
  cases tr with
  | input => simp [columnParent,column]
  | output a k l r =>
    cases j <;> simp [columnParent,column,Option.map_eq_some_iff,GroupedResidualPins.port_iff,and_assoc]

private theorem row_none : rowParent tr = none ↔ rowIndex tr = none := by
  cases tr <;> simp [rowParent,rowIndex]

private theorem col_none : columnParent tr = none ↔ columnIndex tr = none := by
  cases tr <;> simp [columnParent,columnIndex]

/-- Split off the beta that exposes the current positive producer and try
    every possible earlier birth cut of its negative partner, including the
    cut immediately before that beta. -/
private def cuts (xs : List Addr) : List (List Addr × List Addr × Addr) :=
  match xs.getLast? with
  | none => []
  | some cut =>
    let pre := xs.dropLast
    (List.range (pre.length+1)).map fun k => (pre.take k,pre.drop k,cut)

private theorem mem_cuts : (ps,ds,cut) ∈ cuts xs ↔ xs = ps ++ ds ++ [cut] := by
  constructor
  · intro h
    cases last_ : xs.getLast? with
    | none => simp [cuts,last_] at h
    | some c =>
      obtain ⟨pre,rfl⟩ := List.getLast?_eq_some_iff.mp last_
      simp only [cuts,List.getLast?_concat,List.dropLast_concat,List.mem_map] at h
      obtain ⟨k,_,eq⟩ := h
      obtain ⟨rfl,rfl,rfl⟩ := (show _ ∧ _ ∧ _ from by simpa only [Prod.mk.injEq] using eq)
      rw [List.take_append_drop]
  · rintro rfl
    simp only [cuts,List.getLast?_concat,List.dropLast_concat,List.mem_map]
    refine ⟨ps.length,List.mem_range.mpr (by simp; omega),?_⟩
    simp

private def nextRow (t : Term) (g : Net Tag) (p : Producer) (i : Bool) (ds : List Addr) (cut : Addr)
    (prior : Marked × Ports) : Option (Marked × Ports) := do
  let (birth,q) := prior
  guard (full birth q)
  let before ← run birth ds
  let (at_,after) ← event t g p before
  guard (at_ == cut)
  return (after,afterRow t g p i q birth before after (ds ++ [cut]))

private theorem nextRow_iff : nextRow t g p i ds cut (birth,prev) = some (s,q) ↔
    full birth prev = true ∧ ∃ before, run birth ds = some before ∧ event t g p before = some (cut,s) ∧
      q = afterRow t g p i prev birth before s (ds ++ [cut]) := by
  cases f : full birth prev <;> cases r : run birth ds <;> simp [nextRow,f,r,guard,failure]
  rename_i before
  cases e : event t g p before with
  | none => simp
  | some pair =>
    rcases pair with ⟨v,after⟩
    by_cases h : v = cut
    · subst v; simp; grind
    · simp [h]

private def nextColumn (P : PortMap) (t : Term) (g : Net Tag) (n : Producer) (j : Bool) (xs : List Addr)
    (prior : Marked × Ports) : Option (Marked × Ports) := do
  let (s,q) := prior
  guard (full s q)
  return (s,atColumn P t g n j q xs s)

/-- The recursion budget will be obtained from the two finite native
    producer trees. Source scripts are never extended by this procedure. -/
private def scan (P : PortMap) (t : Term) (g : Net Tag) : Nat → Producer → Producer → List Addr → List (Marked × Ports)
  | 0, _, _, _ => []
  | fuel+1, p, n, xs =>
    match rowParent n with
    | some (l,r,i) => (cuts xs).flatMap fun (ps,ds,cut) =>
        (scan P t g fuel l r ps).filterMap (nextRow t g p i ds cut)
    | none => match columnParent p with
      | some (l,r,j) => (scan P t g fuel l r xs).filterMap (nextColumn P t g n j xs)
      | none => ((run (initial t) xs).map fun s => (s,ports P t g (p,n) xs s)).toList

private def nodes : Producer → Nat
  | .input _ => 1
  | .output _ _ p n => nodes p + nodes n + 1

private theorem positive (p : Producer) : 0 < nodes p := by cases p <;> simp [nodes]

private theorem scan_iff (P : PortMap) (t : Term) (g : Net Tag) (fuel : Nat) {p n : Producer}
    (enough : nodes p + nodes n ≤ fuel) : (s,q) ∈ scan P t g fuel p n xs ↔ Reads P t g (p,n) xs s q := by
  induction fuel generalizing p n xs s q with
  | zero => have := positive p; omega
  | succ fuel ih =>
    cases rn : rowParent n with
    | some parent =>
      obtain ⟨l,r,i⟩ := parent
      obtain rfl := row_some.mp rn
      have smaller : nodes l + nodes r ≤ fuel := by change nodes p + (nodes l + nodes r + 1) ≤ _ at enough; omega
      rw [CommRowSourceHistory.row_iff]
      simp only [scan,rn,List.mem_flatMap,List.mem_filterMap]
      constructor
      · rintro ⟨⟨ps,ds,cut⟩,split,⟨birth,prev⟩,prior,later⟩
        obtain ⟨four,before,run_,evt,contents⟩ := nextRow_iff.mp later
        exact ⟨ps,birth,prev,ds,before,cut,(ih smaller).mp prior,four,run_,evt,mem_cuts.mp split,contents⟩
      · rintro ⟨ps,birth,prev,ds,before,cut,prior,four,run_,evt,script,contents⟩
        exact ⟨(ps,ds,cut),mem_cuts.mpr script,(birth,prev),(ih smaller).mpr prior,
          nextRow_iff.mpr ⟨four,before,run_,evt,contents⟩⟩
    | none =>
      have notRow := row_none.mp rn
      cases cp : columnParent p with
      | none =>
        rw [CommRowSourceHistory.base_iff notRow (col_none.mp cp)]
        simp only [scan,rn,cp,Option.mem_toList,Option.map_eq_some_iff,Prod.mk.injEq]
        grind
      | some parent =>
        obtain ⟨l,r,j⟩ := parent
        obtain rfl := col_some.mp cp
        have smaller : nodes l + nodes r ≤ fuel := by change nodes l + nodes r + 1 + nodes n ≤ _ at enough; omega
        rw [CommRowSourceHistory.column_iff notRow]
        simp only [scan,rn,cp,List.mem_filterMap]
        constructor
        · rintro ⟨⟨state,prev⟩,prior,result⟩
          cases h : full state prev <;> simp [nextColumn,h,guard,failure] at result
          obtain ⟨rfl,eq⟩ := result
          exact ⟨prev,(ih smaller).mp prior,h,eq.symm⟩
        · rintro ⟨prev,prior,h,rfl⟩
          exact ⟨(s,prev),(ih smaller).mpr prior,by simp [nextColumn,h,guard]⟩

/-- Keep the marked cut and its two independently reconstructed port families
    before converting them to a table. -/
def readings (P : PortMap) (t : Term) (g : Net Tag) (k : CompleteMeetingKeys.Key) (xs : List Addr) :=
  scan P t g (nodes k.1 + nodes k.2) k.1 k.2 xs

theorem mem_readings :
    (s,q) ∈ readings P t g k xs ↔ Reads P t g k xs s q :=
  scan_iff P t g _ (Nat.le_refl _)

/-- For a supplied finite script the full list of possible marked reports
    can be computed without an oracle or an input-normalization hypothesis. -/
def tables (P : PortMap) (t : Term) (g : Net Tag) (k : CompleteMeetingKeys.Key) (xs : List Addr) :=
  (readings P t g k xs).map fun (s,q) => ProducerShellRows.fastTable s q

theorem mem_tables (ct : t.Closed) : w ∈ tables P t g k xs ↔ CommRowSourceHistory.reports P t g k xs w := by
  rw [CommRowSourceHistory.lexical_iff ct]
  simp only [tables,List.mem_map,Prod.exists,CommRowSourceHistory.reportsWith,ProducerShellRows.fast_eq]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_left fun _ => mem_readings

end S8S10.PortOrigin.CommHistorySearch
