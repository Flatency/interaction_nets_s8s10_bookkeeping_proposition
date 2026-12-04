import S8S10.PortHistoryPermutation
import S8S10.OperandForkSeparation

namespace S8S10.PortOrigin.PortHistory

def Window.tickets : Window → GroupedLambdaSockets.Sockets
  | .body t | .operand t => t

end S8S10.PortOrigin.PortHistory

namespace S8S10.PortOrigin.PortHistorySelection

open PortHistory
open BindingChoice (binding select)
open SourceReportSchedules (Selects)
open PositiveReportSupport (confirmed OffDiagonal)
open FiniteSourceHistory (initial run)
open SparseBindingEvidence (single)
variable {D : Decoder}

abbrev raw (D : Decoder) := reports sourceRead D
def Witness (t : Term) (q : Plan) (d : Bool) :=
  ∃ ps s, ∃ h : History t q ps s, select (h.read (sourceRead t)).visible = some d

def Crossing (t : Term) (q : Plan) :=
  ∃ ps s, ∃ h : History t q ps s, ∃ i j, i ≠ j ∧ ∃ z, z ∈ (h.read (sourceRead t)).wires i j

theorem visible (h : History t q ps s) : (h.read (sourceRead t)).visible i j = some ws →
    ws = (h.read (sourceRead t)).wires i j := by
  induction h generalizing i j ws with
  | start w legal =>
    cases w with
    | body => exact fun hit => (SparseGroupedSource.observe_some.mp hit).2.2
    | operand => exact fun hit => (GateOperandSource.observe_some.mp hit).2.2
  | @cross prev ps s ds u prior side w leg ih =>
    intro hit
    obtain ⟨before,rb,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨now_,rn,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have actual : now_ = (w.source t u).wires i j := by
      cases w with
      | body => exact (SparseGroupedSource.observe_some.mp rn).2.2
      | operand => exact (GateOperandSource.observe_some.mp rn).2.2
    rw [ih rb,actual]; rfl

theorem raw_iff (dec : D g k = some q) : Selects (raw D) t g k d ↔ Witness t q d := by
  constructor
  · rintro ⟨ps,w,⟨q',s,key,h,eq | ⟨i,j,_,eq⟩⟩,sel⟩
    · cases Option.some.inj (dec.symm.trans key)
      exact ⟨ps,s,h,eq ▸ sel⟩
    · subst w
      have all_ := ((BindingChoice.select_eq_some_iff _ _).mp sel).1 (!i) j
      cases i <;> simp [single] at all_
  · rintro ⟨ps,s,h,sel⟩
    exact ⟨ps,_,⟨q,s,dec,h,.inl rfl⟩,sel⟩

theorem off_iff (dec : D g k = some q) : OffDiagonal (raw D) t g k ↔ Crossing t q := by
  constructor
  · rintro ⟨ps,w,⟨q',s,key,h,reported⟩,i,j,ne,pos⟩
    cases Option.some.inj (dec.symm.trans key)
    refine ⟨ps,s,h,i,j,ne,?_⟩
    rcases reported with rfl | ⟨r,c,_,rfl⟩
    · obtain ⟨ws,eq,nonempty⟩ := (Option.any_eq_true ..).mp pos
      exact visible h eq ▸ List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using nonempty)
    · obtain ⟨rfl,rfl,z,seen⟩ := SparseBindingEvidence.single_binding.mp pos
      exact ⟨z,seen⟩
  · rintro ⟨ps,s,h,i,j,ne,z,seen⟩
    refine ⟨ps,_,⟨q,s,dec,h,.inr ⟨i,j,List.isEmpty_eq_false_iff_exists_mem.mpr ⟨z,seen⟩,rfl⟩⟩,i,j,ne,?_⟩
    exact SparseBindingEvidence.single_binding.mpr ⟨rfl,rfl,z,seen⟩

theorem no_decode (off : D g k = none) : ¬ raw D t g k ps w :=
  fun ⟨_,_,key,_⟩ => by simp [off] at key

theorem ann_iff (dec : D g k = some q) : Selects (confirmed (raw D)) t g k true ↔ Witness t q true ∧ ¬ Crossing t q := by
  rw [PositiveReportSupport.ann_iff,raw_iff dec,off_iff dec]

theorem comm_iff (dec : D g k = some q) : Selects (confirmed (raw D)) t g k false ↔ Witness t q false := by
  rw [PositiveReportSupport.comm_iff,raw_iff dec]

/-- The static separation test at the final window eliminates a crossing
    on any legal source history, regardless of the number of prior COMM
    ports or whether any of their remaining cells were ever readable. -/
theorem no_cross (dec : D g k = some q)
    (apart : ∀ i j, i ≠ j → SparseForkSeparation.separated t q.last.tickets i j = true) :
    ¬ OffDiagonal (raw D) t g k := by
  rw [off_iff dec]
  rintro ⟨ps,s,h,i,j,ne,z,mem⟩
  have last := ((h.wire_iff i j z).mp mem).1
  have split := apart i j ne
  cases w : q.last with
  | body k =>
    rw [w] at last split
    exact SparseForkSeparation.no_wire split z ⟨ps,s,h.legal,last⟩
  | operand k =>
    rw [w] at last split
    obtain ⟨p,pm,n,nm,compat⟩ := OperandForkSeparation.necessary h.legal last
    exact (SparseForkSeparation.clash_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp split p pm) n nm)) compat

end S8S10.PortOrigin.PortHistorySelection
