import S8S10.OldNativeCutAgreement

namespace S8S10.PortOrigin.OldReaderConflicts

open SourceReportSchedules (Reports Selects)
open ProducerBindingTransport (Key)

/-- Both patch choices have witnesses at this key. Their scripts and
    tables may differ. -/
def Conflict (D : Reports) (t : Term) (g : Net Tag) (k : Key) : Prop :=
  Selects D t g k false ∧ Selects D t g k true

private theorem native_lift (read : Selects NativeBinderSocketRead.computed t g k d) :
    Selects BinderReturnReference.reports t g k d := by
  obtain ⟨ps,w,rd,pick⟩ := read
  exact ⟨ps,w,.inl (.inl (.inl (.inl rd))),pick⟩

private theorem grouped_lift (ct : t.Closed) (read : Selects BinderSubtreeReference.sourceRows t g k d) :
    Selects BinderReturnReference.reports t g k d := by
  obtain ⟨ps,w,rd,pick⟩ := read
  exact ⟨ps,w,.inl (.inr ((GroupedSocketLamping.reports_iff ct).mpr rd)),pick⟩

private theorem cases_of_no_return (ct : t.Closed) (miss : MultiOwnerBodyReturn.fromKey t g k = none)
    (read : Selects BinderReturnReference.reports t g k d) :
    Selects BinderSocketBirth.combined t g k d ∨ InitialCutDecision.query t g k = some d ∨
      Selects BinderSubtreeReference.sourceRows t g k d := by
  obtain ⟨ps,w,rd,pick⟩ := read
  have base := (BinderReturnReference.no_return ct
    (by simp [MultiOwnerBodyReturn.decode,miss])
    (by simp [IdentityCallerWindow.decode,IdentityCallerWindow.ticket,miss])).mp rd
  rcases base with (direct | tree) | group
  · exact .inl ⟨ps,w,direct,pick⟩
  · exact .inr (.inl ((InitialCutDecision.selects_iff ct).mp ⟨ps,w,tree,pick⟩))
  · exact .inr (.inr ⟨ps,w,(GroupedSocketLamping.reports_iff ct).mp group,pick⟩)

private theorem disjoint (native : Selects BinderSocketBirth.combined t g k a)
    (group : Selects BinderSubtreeReference.sourceRows t g k b) : False := by
  obtain ⟨_,_,rd,_⟩ := native
  obtain ⟨_,_,⟨_,_,_,found,_⟩,_⟩ := group
  exact BinderSubtreeReference.absent (BinderSubtreeReference.disjoint found) rd

/-- An internal birth report cannot add the second choice to a direct
    report. A full birth rules out every direct selection. -/
theorem native_iff (ct : t.Closed) :
    Conflict BinderSocketBirth.combined t g k ↔ Conflict NativeBinderSocketRead.computed t g k := by
  constructor
  · rintro ⟨comm,ann⟩
    obtain h | ⟨bad,_⟩ := (BinderBirthRectangle.combined_selects ct).mp ann
    · obtain c | ⟨_,full⟩ := (BinderBirthRectangle.combined_selects ct).mp comm
      · exact ⟨c,h⟩
      · exact (BinderSocketSeparation.full_no_direct ct full h).elim
    · contradiction
  · rintro ⟨c,a⟩
    exact ⟨(BinderBirthRectangle.combined_selects ct).mpr (.inl c),
      (BinderBirthRectangle.combined_selects ct).mpr (.inl a)⟩

/-- Across the entire old union, all conflicts at a closed input lie
    within one of two readers. No reachability or normal form is required. -/
theorem conflict_iff (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t) :
    Conflict BinderReturnReference.reports t g k ↔
      Conflict NativeBinderSocketRead.computed t g k ∨ Conflict BinderSubtreeReference.sourceRows t g k := by
  constructor
  · rintro ⟨comm,ann⟩
    cases focus : MultiOwnerBodyReturn.fromKey t g k with
    | some f =>
      exact Bool.noConfusion ((ReturnCoverageSpec.decision_iff ct input focus).mp comm).1
    | none =>
      rcases cases_of_no_return ct focus comm with n | i | r
      · rcases cases_of_no_return ct focus ann with n' | i' | r'
        · exact .inl ((native_iff ct).mp ⟨n,n'⟩)
        · exact Bool.noConfusion (OldNativeCutAgreement.agreement i' n)
        · exact (disjoint n r').elim
      · exact (OldGroupedCutAgreement.initial_no_comm t g k i).elim
      · rcases cases_of_no_return ct focus ann with n' | i' | r'
        · exact (disjoint n' r).elim
        · exact Bool.noConfusion (OldGroupedCutAgreement.agree i' r)
        · exact .inr ⟨r,r'⟩
  · rintro (⟨c,a⟩ | ⟨c,a⟩)
    · exact ⟨native_lift c,native_lift a⟩
    · exact ⟨grouped_lift ct c,grouped_lift ct a⟩

end S8S10.PortOrigin.OldReaderConflicts
