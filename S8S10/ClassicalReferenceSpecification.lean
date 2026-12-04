import S8S10.ClassicalReadbackTransport
import S8S10.VisibleObserverRefinement
import S8S10.OracleSpecTransport

namespace S8S10.PortOrigin.ClassicalReferenceSpecification

open Lamping
open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Contract Halt)
open ReachableSourceReference (Represents closedInputs ExpansionClosed)
open LampingPublicCriterion (TerminalGraph retained)
open LampingProjection (encode)
open AG.Readback (ExecutableNet ReadbackDomain)

/-- The public problem admits a fixed mathematical reading of the retained
    data. It has exactly the same obligations as existence of any sound
    single-valued reading; a particular scope assignment is unnecessary. -/
theorem public_reference_iff (D : Reports) (expose : TerminalGraph → V) :
    (∃ (o : Oracle) (sep : VisibleTerminalReference.Separates (expose ∘ retained) o),
      Represents (reader D) closedInputs o ∧ ReferenceAdequate (SourceTableReference.paired (reader D)) o
        ((VisibleObserverRefinement.canonical sep).observe (expose ∘ retained))) ↔
      LampingReportAgreement.StableBindings (reader D) closedInputs ∧
      LampingPublicCriterion.normalHalts D ∧ LampingPublicCriterion.separates D expose ∧
      ExpansionClosed (reader D) := by
  refine Iff.trans ?_ (LampingPublicCriterion.contract_iff D expose)
  constructor
  · rintro ⟨o, sep, rep, valid⟩
    exact ⟨VisibleObserverRefinement.canonical sep, (CompleteKeySpecification.specification ..).mp ⟨o, rep, valid⟩⟩
  · rintro ⟨read, spec⟩
    obtain ⟨o, rep, valid⟩ := (CompleteKeySpecification.specification ..).mpr spec
    obtain ⟨normal, sep, _⟩ := (VisibleTerminalReference.public_exact rep _).mp ⟨read, valid⟩
    refine ⟨o, sep, rep, (ReportLampingStandard.observer_iff valid).mpr ?_⟩
    intro A t k r v closed pre halt seen
    exact (VisibleObserverRefinement.canonical_at normal sep closed pre halt).mpr
      ((LampingProjection.lampingResult_iff closed).mpr ((valid.terminal_iff_normalFormOf closed pre halt).mp seen))

variable {V C : Type} [Lamping.Graph.FiniteNames C] [DecidableEq C]

/-- A fixed conversion sees only the public terminal graph projection. It may
    be undefined on values outside the accepted halts. -/
abbrev Translation (V C : Type) [Lamping.Graph.FiniteNames C] :=
  V → Option (ExecutableNet C × C)

/-- The value is returned by the upstream graph machine on the translated
    wires. Its domain is a proof about that graph. Neither the source program
    nor the history of the native run is an argument to the conversion. -/
def reading (translate : Translation V C) : VisibleTerminalReference.Reading V where
  denotes x v := ∃ g root, translate x = some (g, root) ∧ ReadbackDomain g.graph.net root ∧
    ∃ fuel, g.runFuel root fuel = .done (encode v)
  unique := by
    rintro x v w ⟨g, root, first, domain, _, one⟩ ⟨h, other, second, _, _, two⟩
    cases Option.some.inj (first.symm.trans second)
    exact LampingProjection.encode_injective
      ((g.readback_eq_of_fuel root domain one).symm.trans (g.readback_eq_of_fuel root domain two))

/-- Compare a native halt with a root-normal graph reachable from the same
    source. Each shape includes its address and, for a variable, its binder
    index. No redex order on the native prefix is specified. -/
def TerminalTransfer (D : Reports) (expose : TerminalGraph → V) (translate : Translation V C) : Prop :=
  ∀ {A t fs r}, t.Closed → Halt D A t fs r →
    ∃ g root, translate (expose (retained r)) = some (g, root) ∧
      AG.RootInputs g.graph.net root ∧ AG.Transparency g.graph.net root ∧
      ∃ reference, LampingNormalEndpoint.Endpoint t reference ∧
        ClassicalReadbackTransport.Transfers reference (.inl ()) g.graph root

/-- Exact conversion of terminal soundness for this reading. Upstream
    matching and execution are derived from the transferred observations. -/
theorem terminal_iff (D : Reports) (expose : TerminalGraph → V) (translate : Translation V C) :
    CompleteKeyLampingStandard.EndsAtNeeded D ((reading translate).observe (expose ∘ retained)) ↔
      TerminalTransfer D expose translate := by
  constructor
  · intro ends A t fs r closed halt
    obtain ⟨has, v, ⟨g, root, projected, domain, fuel, ran⟩, result⟩ := ends closed halt
    have normal := (LampingProjection.lampingResult_iff closed).mp
      ((NeededResultSpec.graph_result_iff closed).mpr ⟨has, result⟩)
    obtain ⟨reference, endpoint⟩ := (LampingNormalEndpoint.exists_iff closed).mpr ⟨v, normal⟩
    refine ⟨g, root, projected, domain.1, domain.2.1, reference, endpoint, ?_⟩
    exact (ClassicalReadbackTransport.terminal_readback_iff closed endpoint g root domain.1 domain.2.1).mpr
      ⟨domain, v, normal, g.readback_eq_of_fuel root domain ran, fuel, ran⟩
  · intro transfer A t fs r closed halt
    obtain ⟨g, root, projected, inputs, transparent, reference, endpoint, paths⟩ := transfer closed halt
    obtain ⟨domain, v, normal, _, fuel, ran⟩ :=
      (ClassicalReadbackTransport.terminal_readback_iff closed endpoint g root inputs transparent).mp paths
    obtain ⟨has, result⟩ := (NeededResultSpec.graph_result_iff closed).mp
      ((LampingProjection.lampingResult_iff closed).mpr normal)
    exact ⟨has, v, ⟨g, root, projected, domain, fuel, ran⟩, result⟩

omit [DecidableEq C] in
/-- A rulewise forward simulation supplies the reference endpoint. Root
    redex progress reflects its normality from a native whole-net halt.
    The remaining observation condition compares the actual two graphs. -/
theorem terminal_of_projection (D : Reports) (expose : TerminalGraph → V) (translate : Translation V C)
    (rep : Represents (reader D) closedInputs o) (coupling : LampingReferenceFactor.Relation)
    (initial : ∀ A t, t.Closed → coupling A t (refInit A t) (LampingReferenceFactor.initial t))
    (forward : LampingReferenceFactor.Forward o coupling)
    (progress : LampingReferenceFactor.RedexProgress o coupling)
    (ports : ∀ {A t r reference}, t.Closed → LampingReferenceFactor.Reach o (refInit A t) r →
      AG.GraphReachable (LampingReferenceFactor.initial t) reference → coupling A t r reference →
      Schedule.Terminal (RefStep o) r → ∃ g root, translate (expose (retained r)) = some (g, root) ∧
        AG.RootInputs g.graph.net root ∧ AG.Transparency g.graph.net root ∧
        ClassicalReadbackTransport.Transfers reference (.inl ()) g.graph root) :
    TerminalTransfer D expose translate := by
  intro A t fs r closed halt
  have path := ((rep closed fs r).mpr halt.1).steps
  have stopped := (ref_terminal_iff o r).mpr halt.2
  obtain ⟨reference, reached, related⟩ := LampingReferenceFactor.project forward closed (initial A t closed) path
  obtain ⟨g, root, converted, inputs, transparent, transfers⟩ :=
    ports closed ⟨_, path⟩ reached related stopped
  refine ⟨g, root, converted, inputs, transparent, reference, ⟨reached, ?_⟩, transfers⟩
  intro p application lambda
  obtain ⟨s, step⟩ := progress closed ⟨_, path⟩ reached related p application lambda
  exact stopped s step

/-- Reference validity for an AG reading has three independent obligations.
    The source reports, visible interface and translator are all fixed first. -/
theorem contract_iff (D : Reports) (expose : TerminalGraph → V) (translate : Translation V C) :
    Contract D ((reading translate).observe (expose ∘ retained)) ↔
      LampingReportAgreement.StableBindings (reader D) closedInputs ∧
      TerminalTransfer D expose translate ∧ ExpansionClosed (reader D) :=
  (LampingReportAgreement.contract_iff ..).trans
    (and_congr_right fun _ => and_congr_left fun _ => terminal_iff D expose translate)

/-- An actual two-fan corridor with independently matched arm paths gives the
    first obligation by the existing indexed dispatcher. The transfer of the
    terminal graph and the native inverse standard step are all that remain. -/
theorem reference_of_corridors (D : Reports) (expose : TerminalGraph → V) (translate : Translation V C)
    (sites : ∀ s : SourceDecisionView.Site (reader D) closedInputs,
      ∃ q : LampingReportAgreement.Corridor s, LampingReportAgreement.Corresponds s q) :
    (∃ o, Represents (reader D) closedInputs o ∧
      ReferenceAdequate (SourceTableReference.paired (reader D)) o ((reading translate).observe (expose ∘ retained))) ↔
      TerminalTransfer D expose translate ∧ ExpansionClosed (reader D) :=
  (CompleteKeySpecification.specification ..).trans ((LampingReportAgreement.reference _ _ sites).trans
    (and_congr_left fun _ => terminal_iff D expose translate))

/-- Extract a single native reference representative from the classical
    dispatcher at each corresponding contact, before choosing an observer. -/
theorem oracle_of_corridors (D : Reports)
    (sites : ∀ s : SourceDecisionView.Site (reader D) closedInputs,
      ∃ q : LampingReportAgreement.Corridor s, LampingReportAgreement.Corresponds s q) :
    ∃ o, Represents (reader D) closedInputs o := by
  apply (ReachableSourceReference.exists_iff (fun ct => ct)).mpr
  intro s
  obtain ⟨q, aligned⟩ := sites s
  obtain ⟨rule, dispatched, _, permits⟩ := aligned.rule
  have answer := LampingFanDispatch.computed (q.graph.net.label q.pair.left.val).index
    (q.graph.net.label q.pair.right.val).index
  rw [dispatched, Option.bind_some] at answer
  exact ⟨_, fun b => (permits b).trans (by rw [answer, Option.some.injEq])⟩

/-- An alternative to proving inverse closure under the source standard
    step: replay Flatency's needed graph computation on all-LAPP and finish
    native cleanup. Only this completeness argument selects a witness path. -/
theorem contract_of_needed_replay (D : Reports) (expose : TerminalGraph → V) (translate : Translation V C)
    (rep : Represents (reader D) closedInputs o) (terminals : TerminalTransfer D expose translate)
    (coupling : LampingReferenceFactor.Relation)
    (initial : ∀ t, t.Closed → coupling allLAPP t (refInit allLAPP t) (LampingReferenceFactor.initial t))
    (replay : LampingReferenceFactor.Backward o coupling)
    (cleanup : LampingReferenceFactor.Cleanup o coupling rank) :
    Contract D ((reading translate).observe (expose ∘ retained)) := by
  refine ⟨(ReachableSourceReference.exists_iff (fun ct => ct)).mp ⟨o, rep⟩, ?_, ?_⟩
  · intro A t fs r closed halt
    obtain ⟨has, v, observed, answer⟩ := (terminal_iff D expose translate).mpr terminals closed halt
    exact ⟨v, observed, (LampingProjection.lampingResult_iff closed).mp
      ((NeededResultSpec.graph_result_iff closed).mpr ⟨has, answer⟩)⟩
  · intro t v closed normal
    obtain ⟨has, _⟩ := (NeededResultSpec.graph_result_iff closed).mp
      ((LampingProjection.lampingResult_iff closed).mpr normal)
    obtain ⟨r, ⟨_, path⟩, stop, _⟩ :=
      LampingReferenceFactor.frozen_halt replay cleanup closed has (initial t closed)
    obtain ⟨fs, trace, _⟩ := path.labels
    exact ⟨fs, r, (rep closed fs r).mp trace, (ref_terminal_iff o r).mp stop⟩

/-- Any two representatives of the same source reports make the same choice
    on every reachable live pair, even on inputs with no normal form. -/
theorem oracles_agree (first : Represents R closedInputs o) (second : Represents R closedInputs other) :
    OracleTransport.AgreeOnRuns o other := by
  intro A t r k closed pre p n live
  obtain ⟨fs, path, _⟩ := pre.labels
  let s : SourceDecisionView.Site R closedInputs := ⟨A, t, closed, fs, r, p, n, (first closed fs r).mp path, live⟩
  have allows := (ReachableSourceReference.represents_iff.mp first s (o r p n)).mpr rfl
  exact ((ReachableSourceReference.represents_iff.mp second s (o r p n)).mp allows).symm

/-- Choose one adequate public reference before testing implementations. A
    different representative or an independently adequate terminal reading
    for the same reports gives exactly the same specification, including the
    bound for the same candidate and the same physical observer. -/
theorem candidate_iff (first : Represents R closedInputs o) (second : Represents R closedInputs other)
    (a : ReferenceAdequate (SourceTableReference.paired R) o obs)
    (b : ReferenceAdequate (SourceTableReference.paired R) other newObs)
    (B : Implementation L M) (I : Interpretation L M) (physical : Observer L M) (F : Cost.Bound) :
    MeetsSpec (SourceTableReference.paired R) o B I physical F obs ↔
      MeetsSpec (SourceTableReference.paired R) other B I physical F newObs := by
  have change {oracle : Oracle} {old target : ReferenceObservation}
      (valid : ReferenceAdequate (SourceTableReference.paired R) oracle target)
      (meets : MeetsSpec (SourceTableReference.paired R) oracle B I physical F old) :
      MeetsSpec (SourceTableReference.paired R) oracle B I physical F target := by
    obtain ⟨base, work, sim, nets, sites⟩ := meets
    have same : ∀ {r}, VisibleObserverRefinement.Reached oracle r → Schedule.Terminal (RefStep oracle) r →
        ∀ v, old.denotes r v ↔ target.denotes r v := by
      rintro r ⟨A, t, k, closed, pre⟩ halt v
      exact (base.terminal_iff_normalFormOf closed pre halt).trans (valid.terminal_iff_normalFormOf closed pre halt).symm
    exact ⟨valid, work, VisibleObserverRefinement.reobserve sim same, fun r g rel => nets r g rel.1, sites⟩
  have agree : OracleTransport.AgreeOnRuns o other := oracles_agree first second
  exact ⟨fun m => change b (agree.meets_iff.mp m), fun m => change a (agree.meets_iff.mpr m)⟩

/-- The research question for a declared physical representation and bound.
    The site interpretation, physical observer and public reports are fixed
    outside the existential over implementations. -/
def HasBookkeeping (D : Reports) (expose : TerminalGraph → V)
    (I : Interpretation L M) (physical : Observer L M) (F : Cost.Bound) : Prop :=
  ∃ (o : Oracle) (sep : VisibleTerminalReference.Separates (expose ∘ retained) o),
    Represents (reader D) closedInputs o ∧
    ∃ B : Implementation L M,
      MeetsSpec (SourceTableReference.paired (reader D)) o B I physical F
        ((VisibleObserverRefinement.canonical sep).observe (expose ∘ retained))

/-- Fix any certified oracle and graph-only reading first. Existence of a
    candidate at the stated bound is the very same research question. -/
theorem problem_at_reference (D : Reports) (expose : TerminalGraph → V)
    (I : Interpretation L M) (physical : Observer L M) (F : Cost.Bound)
    (rep : Represents (reader D) closedInputs o) (read : VisibleTerminalReference.Reading V)
    (valid : ReferenceAdequate (SourceTableReference.paired (reader D)) o (read.observe (expose ∘ retained))) :
    HasBookkeeping D expose I physical F ↔
      ∃ B : Implementation L M,
        MeetsSpec (SourceTableReference.paired (reader D)) o B I physical F (read.observe (expose ∘ retained)) := by
  constructor
  · rintro ⟨old, sep, previous, B, meets⟩
    exact ⟨B, (candidate_iff previous rep meets.1 valid B I physical F).mp meets⟩
  · rintro ⟨B, meets⟩
    have contract := (CompleteKeySpecification.specification ..).mp ⟨o, rep, valid⟩
    have criteria := (LampingPublicCriterion.contract_iff D expose).mp ⟨read, contract⟩
    obtain ⟨other, sep, represents, adequate⟩ := (public_reference_iff D expose).mpr criteria
    exact ⟨other, sep, represents, B,
      (candidate_iff rep represents valid adequate B I physical F).mp meets⟩

/-- For a fixed per-arm interpretation, the two existing ways of obtaining
    the binding wires give the same research problem, including its bound. -/
theorem graph_ports_iff (ports : CompletePortLamping.PortMap) (expose : TerminalGraph → V)
    (I : Interpretation L M) (physical : Observer L M) (F : Cost.Bound) :
    HasBookkeeping (CompletePortLamping.graphReports ports) expose I physical F ↔
      HasBookkeeping (CompletePortLamping.sourceReports ports) expose I physical F := by
  constructor <;> rintro ⟨o, sep, rep, B, verified⟩
  · obtain ⟨reported, meets⟩ := (CompletePortLamping.implementation_iff ports o _ B I physical F).mp ⟨rep, verified⟩
    exact ⟨o, sep, reported, B, meets⟩
  · obtain ⟨reported, meets⟩ := (CompletePortLamping.implementation_iff ports o _ B I physical F).mpr ⟨rep, verified⟩
    exact ⟨o, sep, reported, B, meets⟩

end S8S10.PortOrigin.ClassicalReferenceSpecification
