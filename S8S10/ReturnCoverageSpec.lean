import S8S10.ReturnCutCompatibility
import S8S10.ReturnForkIdentity

namespace S8S10.PortOrigin.ReturnCoverageSpec

open BodyReturnDomain (Focus)
open AffineReturnPorts (sites)
open MultiOwnerBodyReturn (fromKey)
open ReturnPortAgreement (cells Exposed)
open BindingChoice (select binding)
open BinderReturnReference (reports)
open SourceDecisionView (Site)
open SourceReportSchedules (reader Selects)
open ReachableSourceReference (closedInputs)
open ProducerBindingTransport (key Key)

/-- Source-use incidence of a return, independent of the fan choice or any
    history witnessing that this return can actually be read. -/
def Diagonal (f : Focus) : Prop := ∀ i j, (∃ a ∈ sites f.row i, a ∈ sites f.col j) ↔ i = j

theorem ann_iff (f : Focus) : select (cells f) = some true ↔ Diagonal f := by
  have geom (i j : Bool) : binding (cells f) i j ↔ ∃ a ∈ sites f.row i, a ∈ sites f.col j := by
    simp [cells,binding]
  constructor
  · intro h i j
    have fits := (((BindingChoice.select_eq_some_iff ..).mp h).2 true).mpr rfl i j
    simpa only [Patch.supports_ann,beq_iff_eq] using (geom i j).symm.trans fits.symm
  · intro diag
    exact BindingChoice.select_by_occupancy true (fun _ _ => rfl) (fun i j => by
      simpa only [Patch.supports_ann,beq_iff_eq] using (geom i j).trans (diag i j))

theorem decision_iff (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (found : fromKey t g k = some f) :
    Selects reports t g k d ↔ d = true ∧ Exposed t f ∧ Diagonal f := by
  rw [ReturnCutCompatibility.choices ct input found]
  cases d with
  | false => simp [ReturnForkPartition.no_comm input found]
  | true => simp [ann_iff]

theorem at_prefix (ct : t.Closed) (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (named : key r p q = some k) (found : fromKey t (compileRoot A t) k = some f) :
    SourceTableSemantics.Justifies (reader reports) t r p q d ↔ d = true ∧ Exposed t f ∧ Diagonal f := by
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps pre]
  exact decision_iff ct (Readback.graphInput_compile A ct) found

theorem same_fork (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (found : fromKey t g k = some f) : Selects reports t g k d ↔
      d = true ∧ Exposed t f ∧ ReturnForkIdentity.SameFork t g f := by
  rw [decision_iff ct input found,← ReturnForkIdentity.ann_iff input found,ann_iff]

/-- Exact source obligations at a reached native site. Failure to obtain a
    return witness or failure of diagonal incidence is a genuine failure of
    coverage for the present reference, never permission to emit COMM. -/
def Requirement (t : Term) (g : Net Tag) (k : Key) : Prop :=
  match fromKey t g k with
  | some f => Exposed t f ∧ ∀ b, sites f.row b = sites f.col b
  | none => ∃ d, ∀ b, BinderSubtreeReference.allows t g k b ↔ b = d

def Sites : Prop := ∀ s : Site (reader reports) closedInputs, ∃ k,
  key s.state s.positive s.negative = some k ∧ Requirement s.term s.state.initialNet k

theorem sites_iff : ReturnCutCompatibility.Sites ↔ Sites := by
  have loc {t : Term} {g : Net Tag} (input : Readback.graphInput? (graphOf g) = some t) (k : Key) :
      ReturnCutCompatibility.SiteRequirement t g k ↔ Requirement t g k := by
    cases found : fromKey t g k with
    | none => simp only [Requirement,ReturnCutCompatibility.SiteRequirement,found]
    | some f =>
      simp only [Requirement,ReturnCutCompatibility.SiteRequirement,found]
      apply and_congr_right
      intro _
      rw [← ReturnForkIdentity.ann_iff_equal_sites input found,Option.isSome_iff_exists]
      exact ⟨fun ⟨b,h⟩ => by cases b with
                               | false => exact (ReturnForkPartition.no_comm input found h).elim
                               | true => exact h,
        fun h => ⟨true,h⟩⟩
  constructor <;> intro h s <;> obtain ⟨k,id,test⟩ := h s <;>
    have input := ReachableSourceReference.source_on_trace (r := refInit s.placement s.term)
      (Readback.graphInput_compile s.placement s.allowed) s.path
  · exact ⟨k,id,(loc input k).mp test⟩
  · exact ⟨k,id,(loc input k).mpr test⟩

theorem specification_iff (obs : ReferenceObservation) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, ReachableSourceReference.Represents (reader reports) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader reports)) o B I phys F obs) ↔
    Sites ∧ CertifiedBookkeepingSpec.Sound reports obs ∧ TerminalReportTables.HasTerminalCertificates reports ∧
      PhysicalAddressReadback.Structural (SourceReportSchedules.completion reports) B I ∧
      CertifiedBookkeepingSpec.Measured reports B phys F := by
  rw [ReturnCutCompatibility.specification_iff,sites_iff]

end S8S10.PortOrigin.ReturnCoverageSpec
