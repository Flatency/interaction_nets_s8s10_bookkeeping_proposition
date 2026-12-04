import S8S10.ReportUnionTrace
import S8S10.SparseGroupedSource

namespace S8S10.PortOrigin.SparseBindingEvidence

open GroupedLambdaSockets (Sockets fromKey)
open SparseGroupedSource (Wire wires observe reports CellWire CertifiedEmpty)
open SourceReportSchedules (Reports Selects reader)
open PositiveReportSupport (confirmed OffDiagonal)
open BindingChoice (binding select)
open FiniteSourceHistory (run initial)
open DescendantWindowSpec (add)
open GroupedConservativeGap (missing sockets)
open GroupedSelfLive (src)

/-- One positive cell of a possibly incomplete snapshot. All other cells
    are unknown, even if they were read on some different source history. -/
def single (i j : Bool) (ws : List SparseGroupedSource.Wire) : FanJointWitness.Cells := fun r c =>
  if r = i ∧ c = j then some ws else none

def positive : Reports := fun t g k ps w =>
  ∃ tickets s i j, fromKey g k = some tickets ∧ run (initial t) ps = some s ∧
    (wires t s tickets i j).isEmpty = false ∧ w = single i j (wires t s tickets i j)

abbrev allRows := add reports positive

theorem single_binding : binding (single i j ws) r c ↔ r = i ∧ c = j ∧ ∃ a, a ∈ ws := by
  cases ws <;> by_cases p : r = i <;> by_cases q : c = j <;> simp_all [single,binding]

theorem partial_no_choice : ¬ Selects positive t g k b := by
  rintro ⟨_,_,⟨_,_,i,j,_,_,_,rfl⟩,hit⟩
  have total := ((BindingChoice.select_eq_some_iff _ _).mp hit).1 (!i) j
  cases i <;> simp [single] at total

theorem raw_choices : Selects allRows t g k b ↔ Selects reports t g k b :=
  (SharedInputGraphSpec.selects_add _ _).trans (or_iff_left partial_no_choice)

theorem off_part (id : fromKey g k = some tickets) :
    OffDiagonal positive t g k ↔ ∃ i j, i ≠ j ∧ ∃ w, CellWire t tickets i j w := by
  constructor
  · rintro ⟨ps,_,⟨u,s,i,j,dec,ran,_,rfl⟩,r,c,diff,hit⟩
    cases Option.some.inj (id.symm.trans dec)
    obtain ⟨rfl,rfl,w,mem⟩ := single_binding.mp hit
    exact ⟨_,_,diff,w,ps,s,ran,mem⟩
  · rintro ⟨i,j,diff,w,ps,s,ran,mem⟩
    exact ⟨ps,_,⟨tickets,s,i,j,id,ran,List.isEmpty_eq_false_iff_exists_mem.mpr ⟨w,mem⟩,rfl⟩,
      i,j,diff,single_binding.mpr ⟨rfl,rfl,w,mem⟩⟩

/-- Including a partly visible wire is essential here. The quantifier on
    the right ranges over every legal finite source script without requiring
    that the other tickets have ever become visible. -/
theorem off_iff (id : fromKey g k = some tickets) :
    OffDiagonal allRows t g k ↔ ∃ i j, i ≠ j ∧ ∃ w, CellWire t tickets i j w := by
  rw [ReportUnionTrace.off_iff,off_part id]
  exact or_iff_right_of_imp (fun ⟨_,_,rd,i,j,ne,bind⟩ => ⟨i,j,ne,SparseGroupedSource.report_wire id rd bind⟩)

theorem comm_iff : Selects (confirmed allRows) t g k false ↔ Selects reports t g k false := by
  rw [PositiveReportSupport.comm_iff,raw_choices]

theorem ann_iff (id : fromKey g k = some tickets) :
    Selects (confirmed allRows) t g k true ↔ Selects reports t g k true ∧
      ∀ i j, i ≠ j → ∀ wire, ¬ CellWire t tickets i j wire := by
  simp only [PositiveReportSupport.ann_iff,raw_choices,off_iff id,not_exists,not_and]

/-- The full snapshot witnessing ANN also witnesses that every forbidden
    cell was observed empty. Its global emptiness is independently tested
    against all histories. Four observations on separate scripts do not
    suffice to manufacture the positive half of this certificate. -/
theorem ann_certified (id : fromKey g k = some tickets) :
    Selects (confirmed allRows) t g k true ↔
      Selects reports t g k true ∧ ∀ i j, i ≠ j → CertifiedEmpty t tickets i j := by
  rw [ann_iff id]
  apply and_congr_right
  intro full
  constructor
  · intro absent i j ne
    obtain ⟨ps,w,⟨tickets',s,dec,ran,eq,total⟩,_⟩ := full
    cases Option.some.inj (dec.symm.trans id)
    obtain ⟨ws,here⟩ := Option.isSome_iff_exists.mp (total i j)
    subst w
    have no : ws = [] := by
      cases ws with
      | nil => rfl
      | cons x xs =>
        have mem : x ∈ wires t s tickets i j := (SparseGroupedSource.observe_some.mp here).2.2 ▸ List.mem_cons_self ..
        exact (absent i j ne x ⟨ps,s,ran,mem⟩).elim
    exact ⟨⟨ps,s,ran,no ▸ here⟩,absent i j ne⟩
  · intro valid i j ne; exact (valid i j ne).2

theorem no_decode (id : fromKey g k = none) : ¬ allRows t g k ps w := by
  rintro (⟨_,_,h,_⟩ | ⟨_,_,_,_,h,_⟩) <;> simp [id] at h

theorem frozen_choice (b : Bool) :
    Selects (confirmed allRows) src GroupedConservativeAudit.g (missing b) d ↔ d = true := by
  have ann := (ann_certified (SparseGroupedSource.decoded b)).mpr
    ⟨PositiveReportSupport.forget ((SparseGroupedSource.choice b).mpr rfl),fun i j ne => SparseGroupedSource.off_diagonal b ne⟩
  exact ⟨fun h => PositiveReportSupport.consistent allRows h ann,fun eq => eq ▸ ann⟩

end S8S10.PortOrigin.SparseBindingEvidence
