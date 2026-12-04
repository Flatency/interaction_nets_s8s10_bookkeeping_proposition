import S8S10.CopiedReturnReference
import S8S10.CopiedPinOrigins
import S8S10.CopiedPinSeparation

namespace S8S10.PortOrigin.CopiedReturnDecisions

open CopiedReturnReference (base reports oldChoice)
open SourceReportSchedules (reader Selects completion)
open ProducerBindingTransport (key Key)
open SourceDecisionView (Site)
open ReachableSourceReference (Represents closedInputs)
open BindingChoice (select binding)
open DynamicCopySockets (pin Pin)

/-- A copied-producer report choosing COMM would force the two distinct
    source-variable uses on its positive producer to be the very same mark. -/
theorem no_new_comm : ¬ Selects CopiedProducerReports.reports t g k false := by
  intro h
  obtain ⟨m,same⟩ := CopiedPinSeparation.comm_pins h
  obtain ⟨l,left,hl⟩ := Option.map_eq_some_iff.mp (same false).1
  obtain ⟨r,right,hr⟩ := Option.map_eq_some_iff.mp (same true).1
  exact CopiedPinOrigins.pin_uses left right (hl.trans hr.symm)

theorem comm_iff : Selects reports t g k false ↔ Selects base t g k false := by
  rw [SharedInputGraphSpec.selects_add]
  simp only [no_new_comm,or_false]

/-- Adding the new reports cannot invalidate any previous proof that a
    named meeting permits exactly ANN, regardless of the input or prefix. -/
theorem ann_preserved (old : ∀ b, Selects base t g k b ↔ b = true) :
    Selects reports t g k d ↔ d = true := by
  cases d with
  | false => exact comm_iff.trans (old false)
  | true => exact iff_of_true ((SharedInputGraphSpec.selects_add ..).mpr (.inl ((old true).mpr rfl))) rfl

/-- Full source evidence for this additional way to read a pair. An
    unoccupied cell, a failed lookup and a missing observation are distinct. -/
def Witness (t : Term) (g : Net Tag) (k : Key) : Prop :=
  ∃ xs w, CopiedProducerReports.reports t g k xs w ∧ (∀ i j, (w i j).isSome = true) ∧
    ∀ i j, binding w i j ↔ i = j

theorem new_iff : Selects CopiedProducerReports.reports t g k d ↔ d = true ∧ Witness t g k := by
  cases d with
  | false => simp [no_new_comm]
  | true =>
    rw [and_iff_right (rfl : true = true)]
    constructor
    · rintro ⟨xs,w,read,ok⟩
      obtain ⟨full_,law⟩ := (BindingChoice.select_eq_some_iff ..).mp ok
      exact ⟨xs,w,read,full_,fun i j => by simpa only [Patch.supports_ann,beq_iff_eq] using ((law true).mpr rfl i j).symm⟩
    · rintro ⟨xs,w,read,full_,shape⟩
      exact ⟨xs,w,read,BindingChoice.select_by_occupancy true full_ (fun i j => by
        simpa only [Patch.supports_ann,beq_iff_eq] using shape i j)⟩

theorem choices (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t) :
    Selects reports t g k d ↔ oldChoice t g k d ∨ (d = true ∧ Witness t g k) := by
  rw [CopiedReturnReference.choices ct input,CopiedReturnReference.Choice,new_iff]

/-- For both kinds of evidence together, at a decoded APP return there
    is never a cross-reader disagreement. Coverage is a separate question. -/
theorem at_return (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (found : MultiOwnerBodyReturn.fromKey t g k = some f) :
    Selects reports t g k d ↔ d = true ∧
      ((ReturnPortAgreement.Exposed t f ∧ ∀ b, AffineReturnPorts.sites f.row b = AffineReturnPorts.sites f.col b) ∨
        Witness t g k) := by
  rw [choices ct input]
  simp only [oldChoice,found]
  grind

theorem prefix_return (ct : t.Closed) (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (named : key r p q = some k) (found : MultiOwnerBodyReturn.fromKey t (compileRoot A t) k = some f) :
    SourceTableSemantics.Justifies (reader reports) t r p q d ↔ d = true ∧
      ((ReturnPortAgreement.Exposed t f ∧ ∀ b, AffineReturnPorts.sites f.row b = AffineReturnPorts.sites f.col b) ∨
        Witness t (compileRoot A t) k) := by
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps pre]
  exact at_return ct (Readback.graphInput_compile A ct) found

/-- With the concrete additional reader, the ONLY possible new conflict
    anywhere is a preexisting COMM against a witnessed diagonal observation. -/
def Requirement (t : Term) (g : Net Tag) (k : Key) : Prop :=
  ((∃ d, oldChoice t g k d) ∨ Witness t g k) ∧
    ¬ (oldChoice t g k false ∧ (oldChoice t g k true ∨ Witness t g k))

def Sites : Prop := ∀ s : Site (reader reports) closedInputs, ∃ k,
  key s.state s.positive s.negative = some k ∧ Requirement s.term s.state.initialNet k

theorem sites_iff : CopiedReturnReference.Sites CopiedProducerReports.reports ↔ Sites := by
  have local_ (t : Term) (g : Net Tag) (k : Key) :
      (∃ d, ∀ b, CopiedReturnReference.Choice CopiedProducerReports.reports t g k b ↔ b = d) ↔ Requirement t g k := by
    simp only [CopiedReturnReference.Choice,new_iff,Requirement,Bool.exists_bool,Bool.forall_bool]
    grind
  constructor <;> intro h s <;> obtain ⟨k,id,ok⟩ := h s
  · exact ⟨k,id,(local_ ..).mp ok⟩
  · exact ⟨k,id,(local_ ..).mpr ok⟩

theorem specification_iff (obs : ReferenceObservation) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, Represents (reader reports) closedInputs o ∧ MeetsSpec (SourceTableReference.paired (reader reports)) o B I phys F obs) ↔
    Sites ∧ CertifiedBookkeepingSpec.Sound reports obs ∧ TerminalReportTables.HasTerminalCertificates reports ∧
      PhysicalAddressReadback.Structural (completion reports) B I ∧ CertifiedBookkeepingSpec.Measured reports B phys F := by
  rw [CopiedReturnReference.specification_iff,sites_iff]

end S8S10.PortOrigin.CopiedReturnDecisions
