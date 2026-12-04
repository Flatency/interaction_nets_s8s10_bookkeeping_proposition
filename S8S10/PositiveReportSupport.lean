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

/-- Candidate mathematical reader. Keep an actual report only if every
    occupied cell of every report at this key is occupied here. This includes
    reports with missing cells and reports that select neither patch. -/
def confirmed (D : Reports) : Reports := fun t g k ps w =>
  D t g k ps w ∧ ∀ ys z, D t g k ys z → ∀ i j, binding z i j → binding w i j

def OffDiagonal (D : Reports) (t : Term) (g : Net Tag) (k : Key) : Prop :=
  ∃ ps w, D t g k ps w ∧ ∃ i j, i ≠ j ∧ binding w i j

theorem forget (rd : Selects (confirmed D) t g k b) : Selects D t g k b :=
  BindingReportSupport.forget (R := D t g k) rd

theorem comm_iff : Selects (confirmed D) t g k false ↔ Selects D t g k false :=
  BindingReportSupport.comm_iff (R := D t g k)

theorem ann_iff : Selects (confirmed D) t g k true ↔ Selects D t g k true ∧ ¬ OffDiagonal D t g k :=
  BindingReportSupport.ann_iff (R := D t g k)

theorem comm_off (hit : Selects D t g k false) : OffDiagonal D t g k :=
  BindingReportSupport.comm_off (R := D t g k) hit

theorem consistent (D : Reports) : Consistent (confirmed D) := by
  exact fun {t g k _ _} => BindingReportSupport.unique (R := D t g k)

/-- Source evidence at one key expressed entirely with the original reader. -/
def Evidence (D : Reports) (t : Term) (g : Net Tag) (k : Key) : Bool → Prop
  | false => Selects D t g k false
  | true => Selects D t g k true ∧ ¬ OffDiagonal D t g k

theorem selects_iff : Selects (confirmed D) t g k b ↔ Evidence D t g k b := by
  cases b
  · exact comm_iff
  · exact ann_iff

theorem coverage_at : (∃ b, Selects (confirmed D) t g k b) ↔
    Selects D t g k false ∨ (Selects D t g k true ∧ ¬ OffDiagonal D t g k) :=
  BindingReportSupport.coverage_iff (R := D t g k)

/-- A previously covered key loses coverage exactly when it had ANN,
    had no COMM, and some report supplied an off-diagonal binding. -/
theorem loses_coverage_iff : ((∃ b, Selects D t g k b) ∧ ¬ ∃ b, Selects (confirmed D) t g k b) ↔
    Selects D t g k true ∧ ¬ Selects D t g k false ∧ OffDiagonal D t g k := by
  classical
  rw [coverage_at,Bool.exists_bool]
  constructor
  · rintro ⟨old,absent⟩
    have noComm := fun h => absent (.inl h)
    have ann := old.resolve_left noComm
    exact ⟨ann,noComm,Classical.byContradiction fun h => absent (.inr ⟨ann,h⟩)⟩
  · rintro ⟨ann,noComm,off⟩
    exact ⟨.inr ann,fun h => h.elim noComm (fun hit => hit.2 off)⟩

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
