import S8S10.BinderAndSubtreeReports

namespace S8S10.PortOrigin.BinderAndSubtreeSpec

open BinderAndSubtreeReports (reports socket subtree)
open BinderPortExposure (Exposed)
open SourceReportSchedules (Selects reader completion)
open SourceDecisionView (Inputs Covered Site)
open ReachableSourceReference (Represents closedInputs)
open ProducerBindingTransport (key Key)
open NamedFanAgreement (Reconciles)
open BindingChoice (select)

/-- Geometry of this pair, before it fires. No choice supplied by a
    candidate oracle or assignment of answers to keys occurs here. -/
structure Checks (t : Term) (g : Net Tag) (k : Key) : Prop where
  exists_wire : ((∃ xs, Exposed t g k xs) ∧ (socket t g k).isSome = true) ∨ (subtree t g k).isSome = true
  overlap : (∃ xs, Exposed t g k xs) → ∀ d, socket t g k = some d → subtree t g k ≠ some (!d)

theorem checks_iff (ct : t.Closed) :
    Checks t g k ↔ (∃ d, Selects reports t g k d) ∧ ¬ (Selects reports t g k true ∧ Selects reports t g k false) := by
  rw [BinderAndSubtreeReports.conflicts_iff ct]
  constructor
  · rintro ⟨cov,no⟩
    constructor
    · rcases cov with ⟨hist,h⟩|h <;> obtain ⟨d,bit⟩ := Option.isSome_iff_exists.mp h
      · exact ⟨d,(BinderAndSubtreeReports.choices ct).mpr (.inl ⟨hist,bit⟩)⟩
      · exact ⟨d,(BinderAndSubtreeReports.choices ct).mpr (.inr bit)⟩
    · rintro ⟨hist,d,one,two⟩
      exact no hist d one two
  · rintro ⟨⟨d,h⟩,no⟩
    constructor
    · rcases (BinderAndSubtreeReports.choices ct).mp h with ⟨hist,h⟩|h
      · exact .inl ⟨hist,Option.isSome_iff_exists.mpr ⟨d,h⟩⟩
      · exact .inr (Option.isSome_iff_exists.mpr ⟨d,h⟩)
    · intro hist b one two
      exact no ⟨hist,b,one,two⟩

def AllSites (P : Inputs) := ∀ s : Site (reader reports) P,
  ∃ k, key s.state s.positive s.negative = some k ∧ Checks s.term s.state.initialNet k

/-- Quantify only pairs reached by the reference from the chosen inputs.
    Unreachable producer histories can overlap or have no interpretation. -/
theorem allSites_iff (ct : ∀ {A t}, P A t → t.Closed) :
    AllSites P ↔ Covered (reader reports) P ∧ Reconciles reports P := by
  rw [NamedFanAgreement.iff_unique ct]
  constructor
  · intro all
    constructor
    · intro s
      obtain ⟨k,named,ok⟩ := all s
      obtain ⟨d,rd⟩ := ((checks_iff (ct s.allowed)).mp ok).1
      exact ⟨d,(SharedInputGraphSpec.named reports named).mpr rd⟩
    · intro s a b l r
      obtain ⟨k,named,ok⟩ := all s
      have no := ((checks_iff (ct s.allowed)).mp ok).2
      have one := (SharedInputGraphSpec.named reports named).mp l
      have two := (SharedInputGraphSpec.named reports named).mp r
      cases a <;> cases b <;> first | rfl | exact (no ⟨one,two⟩).elim | exact (no ⟨two,one⟩).elim
  · rintro ⟨cov,unique⟩ s
    obtain ⟨d,rd⟩ := cov s
    obtain ⟨_,_,⟨k,named,_⟩,_⟩ := (show SourceTableSemantics.Justifies _ _ _ _ _ _ from rd)
    refine ⟨k,named,(checks_iff (ct s.allowed)).mpr ⟨⟨d,(SharedInputGraphSpec.named reports named).mp rd⟩,?_⟩⟩
    rintro ⟨yes,no⟩
    exact Bool.noConfusion (unique s ((SharedInputGraphSpec.named reports named).mpr yes) ((SharedInputGraphSpec.named reports named).mpr no))

/-- Positions, access, and lexical tests at live pairs; needed readback on
    actual halts; existence of a finite conservative halt when a normal
    form exists. These are the three reference obligations. -/
structure Reference (obs : ReferenceObservation) : Prop where
  sites : AllSites closedInputs
  sound : ∀ {A t fs z} (ct : t.Closed), TerminalReportTables.Decisions reports A t fs z →
    ∃ (h : Lamping.Lambda.HasNF (LampingProjection.encode t)) (v : Term), obs.denotes z v ∧
      NeededResultSpec.result ct h = LampingProjection.encode v
  frozen : ∀ {t : Term}, t.Closed → Lamping.Lambda.HasNF (LampingProjection.encode t) →
    ∃ fs z, TerminalReportTables.Decisions reports allLAPP t fs z

theorem reference_iff : NeededResultSpec.Reference reports obs ↔ Reference obs := by
  constructor
  · intro ref
    exact ⟨(allSites_iff (fun h => h)).mpr ⟨ref.coverage,ref.agreement⟩,ref.sound,ref.frozen⟩
  · intro ref
    obtain ⟨cov,agree⟩ := (allSites_iff (fun h => h)).mp ref.sites
    exact ⟨cov,agree,ref.sound,ref.frozen⟩

theorem specification_iff (obs : ReferenceObservation) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, Represents (reader reports) closedInputs o ∧ MeetsSpec (SourceTableReference.paired (reader reports)) o B I phys F obs) ↔
      Reference obs ∧ PhysicalAddressReadback.Structural (completion reports) B I ∧ CertifiedBookkeepingSpec.Measured reports B phys F := by
  rw [NeededResultSpec.specification_iff,reference_iff]

end S8S10.PortOrigin.BinderAndSubtreeSpec
