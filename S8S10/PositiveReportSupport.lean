import S8S10.PositiveReportSupportCore
import S8S10.NeededResultSpec
import S8S10.SharedInputGraphSpec
import S8S10.BindingReportSupport

namespace S8S10.PortOrigin.PositiveReportSupport

open SourceReportSchedules (Reports Selects reader completion Consistent)
open BindingChoice (binding select)
open ProducerBindingTransport (Key key)
open ReachableSourceReference (closedInputs Represents)
open SourceDecisionView (Site Inputs)
open LampingProjection (LampingResult)

/-- Every waiting pair reached along a prefix of the candidate relation,
    including prefixes that have no terminal continuation. -/
def Covered (D : Reports) (P : Inputs) : Prop := ∀ s : Site (reader (confirmed D)) P, ∃ k,
  key s.state s.positive s.negative = some k ∧
  (Selects D s.term s.state.initialNet k false ∨
    (Selects D s.term s.state.initialNet k true ∧ ¬ OffDiagonal D s.term s.state.initialNet k))

theorem coverage_iff : SourceDecisionView.Covered (reader (confirmed D)) P ↔ Covered D P := by
  constructor
  · intro all s
    obtain ⟨d,hit⟩ := all s
    obtain ⟨_,_,⟨k,id,_⟩,_⟩ := (show SourceTableSemantics.Justifies _ _ _ _ _ _ from hit)
    exact ⟨k,id,coverage_at.mp ⟨d,(SharedInputGraphSpec.named _ id).mp hit⟩⟩
  · intro all s
    obtain ⟨k,id,ok⟩ := all s
    obtain ⟨d,hit⟩ := coverage_at.mpr ok
    exact ⟨d,(SharedInputGraphSpec.named _ id).mpr hit⟩

theorem reconciles (D : Reports) : NamedFanAgreement.Reconciles (confirmed D) closedInputs := by
  refine NamedFanAgreement.of_unique (D := confirmed D) (P := closedInputs) ?_ (fun h => h)
  intro s a b l r
  obtain ⟨_,_,⟨k,id,_⟩,_⟩ := (show SourceTableSemantics.Justifies _ _ _ _ _ _ from l)
  exact consistent D ((SharedInputGraphSpec.named _ id).mp l) ((SharedInputGraphSpec.named _ id).mp r)

/-- A terminal certificate needs the selected evidence at exactly the
    contacts actually committed along its raw native trace. -/
structure TerminalEvidence (D : Reports) (A : Placement) (t : Term) (fs : List Frame) (z : RefState) : Prop where
  raw : ∃ o, Schedule.Trace (RefFire o) fs (refInit A t) z
  terminal : NoActivePair nativeSignature z.net
  contacts : ∀ c ∈ TraceSourceJoin.contacts [] fs, ∃ k, key c.state c.positive c.negative = some k ∧
    Evidence D t (compileRoot A t) k c.answer

theorem terminal_iff : TerminalReportTables.Decisions (confirmed D) A t fs z ↔ TerminalEvidence D A t fs z := by
  constructor
  · intro cert
    refine ⟨cert.raw,cert.terminal,?_⟩
    intro c mem
    obtain ⟨k,id,pick⟩ := cert.choices c mem
    exact ⟨k,id,selects_iff.mp ((pick _).mpr rfl)⟩
  · intro cert
    refine ⟨cert.raw,cert.terminal,?_⟩
    intro c mem
    obtain ⟨k,id,ev⟩ := cert.contacts c mem
    have hit := selects_iff.mpr ev
    exact ⟨k,id,fun b => ⟨fun h => consistent D h hit,fun eq => eq ▸ hit⟩⟩

structure Requirements (D : Reports) (obs : ReferenceObservation) : Prop where
  coverage : Covered D closedInputs
  sound : ∀ {A t fs z}, t.Closed → TerminalEvidence D A t fs z → ∃ v, obs.denotes z v ∧ LampingResult t v
  frozen : ∀ {t v}, t.Closed → LampingResult t v → ∃ fs z, TerminalEvidence D allLAPP t fs z

theorem reference_iff : CertifiedBookkeepingSpec.Reference (confirmed D) obs ↔ Requirements D obs := by
  constructor
  · intro ref_
    exact ⟨coverage_iff.mp ref_.coverage,fun ct cert => ref_.sound ct (terminal_iff.mpr cert),
      fun ct nf => (ref_.frozen ct nf).elim fun fs h => h.elim fun z cert => ⟨fs,z,terminal_iff.mp cert⟩⟩
  · intro req
    exact ⟨coverage_iff.mpr req.coverage,reconciles D,fun ct cert => req.sound ct (terminal_iff.mp cert),
      fun ct nf => (req.frozen ct nf).elim fun fs h => h.elim fun z cert => ⟨fs,z,terminal_iff.mpr cert⟩⟩

/-- Isolate the candidate's remaining obligations for the same fixed
    implementation, interpretation, observer, bound and observation. -/
theorem implementation_iff (D : Reports) (obs : ReferenceObservation) (B : Implementation L M)
    (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, Represents (reader (confirmed D)) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader (confirmed D))) o B I phys F obs) ↔
      Requirements D obs ∧ PhysicalAddressReadback.Structural (completion (confirmed D)) B I ∧
        CertifiedBookkeepingSpec.Measured (confirmed D) B phys F := by
  rw [CertifiedBookkeepingSpec.specification_iff,reference_iff]

end S8S10.PortOrigin.PositiveReportSupport
