import S8S10.DirectSocketScope
import S8S10.BinderBirthLamping

namespace S8S10.PortOrigin.BinderSocketSeparation

open Development (Mark)
open MarkedScopeOrder (before path)
open BinderSocketBirth (Pins)
open VariablePortReference (owner)
open FiniteSourceHistory (run initial)
open SourceReportSchedules (reader Selects Consistent Reports)
open SourceTableSemantics (Justifies)
open ReachableSourceReference (Represents closedInputs)
open DescendantWindowSpec (add)
open BindingChoice (select)
open FanJointWitness (Cells)

private theorem not_before (h : a <+: b) : before a b = false := by
  obtain ⟨tail,rfl⟩ := h
  induction a with
  | nil => cases tail <;> rfl
  | cons d ds ih => simpa [before] using ih

/-- The new binder descends from the function-side use; the old variable
    lies on the opposite side. This excludes an edge in *every* snapshot,
    whether earlier, later or on a different source schedule. -/
theorem excluded (order : before (path m) (path x) = true) (start : run (initial t) ps = some s) :
    owner s x ≠ some (Lineage.inserted m b) := by
  intro edge
  have parent := DirectSocketScope.ancestor start edge
  rw [MarkedScopeOrder.inserted] at parent
  rw [not_before ((List.prefix_append ..).trans parent)] at order
  contradiction

def empty : Cells := fun _ _ => some []

private theorem empty_choice : select empty = none := by decide

theorem cells_empty (p : Pins) (order : p.ordered = true) (start : run (initial t) ps = some s) :
    p.native.cells (owner s) = empty := by
  have eq := DirectSocketScope.table_congr (a := p.native) (f := fun x b => owner s x == some b) (g := fun _ _ => false) (by
    intro b pos x neg _
    have hit : b ∈ p.rows.map (Lineage.inserted · p.object) := by simpa [BinderSocketBirth.Pins.rows,BinderSocketBirth.Pins.native] using pos
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hit
    have sep := List.all_eq_true.mp (List.all_eq_true.mp order m hm) x neg
    simpa only [beq_eq_false_iff_ne] using excluded (b := p.object) sep start)
  change DirectSocketScope.table p.native _ = _
  rw [eq]
  funext i j
  simp [DirectSocketScope.table,empty]

theorem direct_empty (dec : BinderSocketBirth.decode t g k = some p) (order : p.ordered = true)
    (rd : NativeBinderSocketRead.source t g k ps w) : w = empty := by
  obtain ⟨a,s,found,start,obs⟩ := rd
  cases Option.some.inj (found.symm.trans (BinderSocketBirth.native dec))
  unfold NativeBinderSocketRead.observe at obs
  split at obs
  next => exact (Option.some.inj obs).symm.trans (cells_empty p order start)
  next => contradiction

def useBirth (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) :=
  (BinderSocketBirth.decode t g k).any Pins.ordered

theorem use_of_birth (rd : BinderSocketBirth.reports t g k ps w) : useBirth t g k = true := by
  obtain ⟨p,_,_,_,_,dec,_⟩ := (show BinderSocketBirth.reports _ _ _ _ _ from rd)
  simp [useBirth,dec,BinderSocketBirth.required_order dec rd]

theorem no_direct (yes : useBirth t g k = true) (rd : NativeBinderSocketRead.source t g k ps w) : select w = none := by
  cases dec : BinderSocketBirth.decode t g k with
  | none => simp [useBirth,dec] at yes
  | some p =>
    exact direct_empty dec (by simpa [useBirth,dec] using yes) rd ▸ empty_choice

/-- A complete birth and any decisive direct observation exclude one
    another even if their witnesses use unrelated finite source scripts. -/
theorem full_no_direct (ct : t.Closed) (born : BinderBirthRectangle.Full t g k) :
    ¬ Selects NativeBinderSocketRead.computed t g k d := by
  obtain ⟨p,_,_,_,dec,start,⟨win⟩,_⟩ := born
  have yes : useBirth t g k = true := by simp [useBirth,dec,BinderSocketBirth.ordered start win]
  rintro ⟨ps,w,rd,pick⟩
  rw [no_direct yes ((NativeBinderSocketRead.reports_iff ct).mp rd)] at pick
  contradiction

theorem consistent_iff : Consistent BinderSocketBirth.combined ↔ Consistent NativeBinderSocketRead.computed :=
  BinderBirthRectangle.combined_consistent_iff.trans ⟨And.left,fun h => ⟨h,fun ct f => full_no_direct ct f⟩⟩

/-- Choose the source observation method from the two producer histories.
    A positive test still requires the input Lamping graph, source history,
    and witnesses in each relevant arm to obtain any decision. -/
def reports : Reports := fun t g k ps w =>
  if useBirth t g k then BinderBirthLamping.reports t g k ps w else NativeBinderSocketRead.computed t g k ps w

/-- The geometry test removes only reports which cannot select a patch.
    Witness scripts and the full four lists are identical for each success. -/
theorem decisive_iff (ct : t.Closed) (pick : select w = some d) :
    reports t g k ps w ↔ BinderSocketBirth.combined t g k ps w := by
  unfold reports
  split
  next yes =>
    rw [BinderBirthLamping.reports_iff ct,← BinderSocketBirth.computed_iff ct]
    refine ⟨Or.inr,fun h => h.elim (fun direct => ?_) id⟩
    have no := no_direct yes ((NativeBinderSocketRead.reports_iff ct).mp direct)
    simp [no] at pick
  next no =>
    refine ⟨Or.inl,fun h => h.elim id (fun born => ?_)⟩
    exact (no (use_of_birth ((BinderSocketBirth.computed_iff ct).mp born))).elim

theorem coverage_iff (ct : t.Closed) :
    Selects reports t g k d ↔
      if useBirth t g k then d = false ∧ BinderBirthRectangle.Full t g k else Selects NativeBinderSocketRead.computed t g k d := by
  by_cases yes : useBirth t g k = true
  · simpa only [Selects,reports,yes,if_true,BinderBirthLamping.reports_iff ct,← BinderSocketBirth.computed_iff ct] using
      (BinderBirthRectangle.selects_iff (g := g) (k := k) (d := d) ct)
  · simp only [Selects,reports,if_neg yes]

theorem specification_iff (other : Reports) (obs : ReferenceObservation) (o : Oracle) (B : Implementation L M)
    (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    let R := reader (add reports other)
    let S := reader (add BinderSocketBirth.combined other)
    (Represents R closedInputs o ∧ MeetsSpec (SourceTableReference.paired R) o B I phys F obs) ↔
      (Represents S closedInputs o ∧ MeetsSpec (SourceTableReference.paired S) o B I phys F obs) := by
  dsimp only
  have eq {t : Term} (ct : t.Closed) :
      Justifies (reader (add reports other)) t = Justifies (reader (add BinderSocketBirth.combined other)) t := by
    funext r p n d
    apply propext
    constructor
    · rintro ⟨ps,w,⟨k,key,rd⟩,pick⟩
      exact ⟨ps,w,⟨k,key,(or_congr (decisive_iff ct pick) Iff.rfl).mp rd⟩,pick⟩
    · rintro ⟨ps,w,⟨k,key,rd⟩,pick⟩
      exact ⟨ps,w,⟨k,key,(or_congr (decisive_iff ct pick) Iff.rfl).mpr rd⟩,pick⟩
  exact ⟨LampingCheckpointWires.transfer_justifies (fun ct => eq ct),
    LampingCheckpointWires.transfer_justifies (fun ct => (eq ct).symm)⟩

end S8S10.PortOrigin.BinderSocketSeparation
