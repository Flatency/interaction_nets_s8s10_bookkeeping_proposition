import S8S10.BindingChoice

namespace S8S10.PortOrigin.BindingReportSupport

open BindingChoice (binding select)

/-- Reports for one fixed pair of producers. A cell with no observation is
    allowed to occur in a report supplying positive evidence at another cell. -/
abbrev Family (Script : Type u) (W : Type v) := Script → (Bool → Bool → Option (List W)) → Prop

variable {R : Family Script W}

def confirmed (R : Family Script W) : Family Script W := fun xs w =>
  R xs w ∧ ∀ ys z, R ys z → ∀ i j, binding z i j → binding w i j

def Selects (R : Family Script W) (d : Bool) : Prop :=
  ∃ xs w, R xs w ∧ select w = some d

def OffDiagonal (R : Family Script W) : Prop :=
  ∃ xs w, R xs w ∧ ∃ i j, i ≠ j ∧ binding w i j

theorem forget (h : Selects (confirmed R) d) : Selects R d := by
  obtain ⟨xs,w,⟨report,_⟩,picked⟩ := h
  exact ⟨xs,w,report,picked⟩

private theorem support (picked : select w = some d) (i j : Bool) :
    Patch.supports d i j = true ↔ binding w i j :=
  (((BindingChoice.select_eq_some_iff w d).mp picked).2 d).mpr rfl i j

theorem comm_iff : Selects (confirmed R) false ↔ Selects R false := by
  refine ⟨forget,?_⟩
  rintro ⟨xs,w,read,pick⟩
  exact ⟨xs,w,⟨read,fun _ _ _ i j _ => (support pick i j).mp (Patch.supports_comm i j)⟩,pick⟩

theorem ann_iff : Selects (confirmed R) true ↔ Selects R true ∧ ¬ OffDiagonal R := by
  constructor
  · intro hit
    refine ⟨forget hit,?_⟩
    obtain ⟨_,w,⟨_,all⟩,pick⟩ := hit
    rintro ⟨ys,z,read,i,j,ne,entry⟩
    exact ne (by simpa [Patch.supports_ann] using (support pick i j).mpr (all ys z read i j entry))
  · rintro ⟨⟨xs,w,read,pick⟩,none⟩
    refine ⟨xs,w,⟨read,?_⟩,pick⟩
    intro ys z other i j entry
    by_cases eq : i = j
    · exact (support pick i j).mp (by simp [Patch.supports_ann,eq])
    · exact (none ⟨ys,z,other,i,j,eq,entry⟩).elim

theorem comm_off (hit : Selects R false) : OffDiagonal R := by
  obtain ⟨xs,w,read,pick⟩ := hit
  exact ⟨xs,w,read,false,true,by decide,(support pick ..).mp (Patch.supports_comm ..)⟩

theorem unique (l : Selects (confirmed R) a) (r : Selects (confirmed R) b) : a = b := by
  cases a <;> cases b <;> first
    | rfl
    | exact ((ann_iff.mp r).2 (comm_off (comm_iff.mp l))).elim
    | exact ((ann_iff.mp l).2 (comm_off (comm_iff.mp r))).elim

theorem coverage_iff : (∃ b, Selects (confirmed R) b) ↔
    Selects R false ∨ (Selects R true ∧ ¬ OffDiagonal R) := by
  rw [Bool.exists_bool]
  exact or_congr comm_iff ann_iff

end S8S10.PortOrigin.BindingReportSupport
