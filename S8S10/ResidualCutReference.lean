import S8S10.ResidualCutReports
import S8S10.ResidualGroupedAgreement
import S8S10.OldNativeCutAgreement

namespace S8S10.PortOrigin.ResidualCutReference

open SourceReportSchedules (reader Selects)
open ProducerBindingTransport (key)
open BindingChoice (binding select)
open ResidualCutReports (choice)

abbrev base := CopiedReturnReference.reports
abbrev reports := DescendantWindowSpec.add base ResidualCutReports.reports

/-- A residual cut report excludes every old source of COMM, with no
    requirement that the old report use the same source script. -/
theorem excludes (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (read : ResidualCutReports.reports t g k xs w) : ¬ Selects base t g k false := by
  obtain ⟨pre,s,e,_,ran,hit,_,_⟩ := read
  obtain ⟨⟨old,win,_⟩,_⟩ := ResidualInitialCut.read_spec hit
  have nat_ := OldNativeCutAgreement.no_native_comm (t := t) win
  have grp : ¬ Selects BinderSubtreeReference.graphRows t g k false := by
    rintro ⟨p,a,rd,sel⟩
    exact ResidualGroupedAgreement.no_group_comm ct ran hit ⟨p,a,(GroupedSocketLamping.reports_iff ct).mp rd,sel⟩
  have ini : ¬ Selects InputGraphSocketBindings.computed t g k false := fun h =>
    OldGroupedCutAgreement.initial_no_comm t g k ((InitialCutDecision.selects_iff ct).mp h)
  have ret : ¬ Selects BinderReturnReference.returns t g k false := by
    intro h
    obtain ⟨f,found,_,pick⟩ := (ReturnPortAgreement.selects_iff ct input).mp h
    exact ReturnForkPartition.no_comm input found pick
  rw [CopiedReturnDecisions.comm_iff]
  change ¬ Selects (DescendantWindowSpec.add _ BinderReturnReference.returns) _ _ _ _
  simp only [SharedInputGraphSpec.selects_add,BinderSubtreeReference.reports,BinderSubtreeReference.base,ret,ini,grp,nat_,or_self,not_false_eq_true]

theorem comm_iff : Selects reports t g k false ↔ Selects base t g k false := by
  rw [SharedInputGraphSpec.selects_add]
  simp only [ResidualCutReports.no_comm,or_false]

/-- Unrestricted union. No guard or priority test runs the old classifier
    before admitting new source evidence. -/
theorem old_preserved (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (covered : ∃ d, Selects base t g k d) : Selects reports t g k b ↔ Selects base t g k b := by
  rw [SharedInputGraphSpec.selects_add]
  refine or_iff_left_of_imp ?_
  rintro ⟨xs,w,rd,pick⟩
  cases b with
  | false => exact (ResidualCutReports.no_comm ⟨xs,w,rd,pick⟩).elim
  | true =>
    obtain ⟨d,h⟩ := covered
    cases d with
    | false => exact (excludes ct input rd h).elim
    | true => exact h

/-- The only newly admitted decisions are witnessed diagonal bindings. -/
def Witness (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) := ∃ xs w,
  ResidualCutReports.reports t g k xs w ∧ (∀ i j, (w i j).isSome = true) ∧ ∀ i j, binding w i j ↔ i = j

theorem new_iff : Selects ResidualCutReports.reports t g k d ↔ d = true ∧ Witness t g k := by
  cases d with
  | false => simp [ResidualCutReports.no_comm]
  | true =>
    rw [and_iff_right (rfl : true = true)]
    constructor
    · rintro ⟨xs,w,rd,pick⟩
      obtain ⟨full_,all_⟩ := (BindingChoice.select_eq_some_iff ..).mp pick
      exact ⟨xs,w,rd,full_,fun i j => by simpa only [Patch.supports_ann,beq_iff_eq] using ((all_ true).mpr rfl i j).symm⟩
    · rintro ⟨xs,w,rd,full_,binds⟩
      exact ⟨xs,w,rd,BindingChoice.select_by_occupancy true full_ (fun i j => by
        simpa only [Patch.supports_ann,beq_iff_eq] using binds i j)⟩

theorem at_residual (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (hit : Selects ResidualCutReports.reports t g k true) :
    Selects reports t g k d ↔ d = true := by
  cases d with
  | true => exact iff_of_true ((SharedInputGraphSpec.selects_add ..).mpr (.inr hit)) rfl
  | false =>
    obtain ⟨_,_,rd,_⟩ := hit
    simp [comm_iff,excludes ct input rd]

theorem conflict_iff (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t) :
    (Selects reports t g k false ∧ Selects reports t g k true) ↔
      Selects base t g k false ∧ Selects base t g k true := by
  rw [comm_iff]
  exact and_congr_right (fun no => old_preserved ct input ⟨false,no⟩)

end S8S10.PortOrigin.ResidualCutReference
