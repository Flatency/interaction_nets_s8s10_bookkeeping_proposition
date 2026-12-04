import S8S10.GateBaseCuts

namespace S8S10.PortOrigin.GateLegacySeparation

open PositiveReportSupport (OffDiagonal)
open ProducerBindingTransport (Key)

/-- Earlier readers may recover a positive wire even when they cannot read a
    whole table. Distinct uses enclosing a common initial cut exclude cross
    wires independently of whether this cut itself ever selects ANN. -/
def checked (t : Term) (g : Net Tag) (k : Key) : Bool :=
  ((LampingBinderCut.window g k).any fun w => (w.pins.commonCut t).isSome && GroupedConservativeWindows.diagonal w) &&
  GateBaseCuts.safeReturns t g k && (GroupedResidualPins.decode g k).isNone && (EagerBodyPins.decode g k).isNone &&
  (GroupedLambdaSockets.fromKey g k).all (fun q => SparseForkSeparation.separated t q false true && SparseForkSeparation.separated t q true false)

theorem sound (ct : t.Closed) (valid : checked t g k = true) : ¬ OffDiagonal SparseReferenceSchedules.raw t g k := by
  simp only [checked,Bool.and_eq_true,Option.isNone_iff_eq_none] at valid
  obtain ⟨⟨⟨⟨window_,ret⟩,nil⟩,novel⟩,groups⟩ := valid
  obtain ⟨w,loc,cmp⟩ := (Option.any_eq_true ..).mp window_
  obtain ⟨cut,diag⟩ := Bool.and_eq_true_iff.mp cmp
  obtain ⟨addr,common⟩ := Option.isSome_iff_exists.mp cut
  intro counter
  rcases ReportUnionTrace.off_iff.mp counter with body | sparse
  · obtain ⟨ps,rows,rd,i,j,ne,wire⟩ := body
    obtain ⟨origin,a,b⟩ := GateBaseCuts.shared ct loc common ret nil ((BodyReportExtension.raw_at_old novel).mp rd) ne wire
    have eq : j = !i := by cases i <;> cases j <;> simp_all
    subst j
    have separated := List.all_eq_true.mp diag i (by cases i <;> simp)
    have both := List.any_eq_true.mpr ⟨origin,a,List.contains_iff_mem.mpr b⟩
    simp [both] at separated
  · cases eq : GroupedLambdaSockets.fromKey g k with
    | none => exact (fun ⟨_,_,rd,_⟩ => SparseBindingEvidence.no_decode eq rd) sparse
    | some q =>
      simp only [eq,Option.all_some,Bool.and_eq_true] at groups
      obtain ⟨i,j,ne,z,hit⟩ := (SparseBindingEvidence.off_iff eq).mp sparse
      exact SparseForkSeparation.no_wire (by cases i <;> cases j <;> first | contradiction | exact groups.1 | exact groups.2) z hit

end S8S10.PortOrigin.GateLegacySeparation
