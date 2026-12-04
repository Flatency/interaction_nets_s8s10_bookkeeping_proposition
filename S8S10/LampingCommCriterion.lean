import S8S10.CommHistoryCompatibility
import S8S10.CommHistoryLamping
import S8S10.FrozenBetaSimulation
import S8S10.LampingNormalEndpoint

namespace S8S10.PortOrigin.LampingCommCriterion

open Lamping
open Lambda.Labelled (LTerm)
open LampingReferenceFactor (GraphFor)
open LampingPortContinuation renaming start → sourceLabel
open CompletePortLamping (PortMap)
open CompleteMeetingKeys (Key)
open CommHistoryCompatibility (confirmed)
open CommHistoryLamping (Audit Report)
open SourceDecisionView (Site)
open ReachableSourceReference (closedInputs Represents FrozenHalt)
open LampingPublicCriterion (TerminalGraph retained)
open RetainedAddressCriterion (Certifies reading)

/-- Recheck this script after the chosen upstream prefix, using the
    original variable-to-binder loop if all descendants were erased. -/
def graphReports {t : Term} (P : PortMap) (input : Net Tag) (k : Key) {g : GraphFor t}
    (_pre : AG.GraphTrace (LampingReferenceFactor.initial t) g ss) :
    BindingReportSupport.Family (List Source.Addr) (Development.Mark × Development.Mark) :=
  fun xs w => ∃ (z : GraphFor t) (ds : List AG.Schema) (b : LTerm)
    (whole : Lambda.ParallelHistory (sourceLabel t).erase b.erase),
    AG.GraphTrace g z ds ∧ Audit [xs] z (ss ++ ds) b whole ∧ Report z whole P input k xs w

theorem graph_reports_iff (ct : t.Closed) {g : GraphFor t} (pre : AG.GraphTrace (LampingReferenceFactor.initial t) g ss) :
    graphReports P input k pre xs w ↔ CommRowSourceHistory.reports P t input k xs w := by
  constructor
  · rintro ⟨_,_,_,_,_,audit,hit⟩
    exact (audit.reports_iff ct (List.mem_singleton_self xs) (List.prefix_refl xs)).mpr hit
  · intro hit
    obtain ⟨z,ds,b,whole,go,_,audit,_⟩ := CommHistoryLamping.common ct pre [xs]
    exact ⟨z,ds,b,whole,go,audit,(audit.reports_iff ct (List.mem_singleton_self xs) (List.prefix_refl xs)).mp hit⟩

abbrev reports (P : PortMap) := confirmed (CommRowSourceHistory.reports P)
abbrev reader (P : PortMap) := CompleteKeyReference.reader (reports P)

/-- A live pair can be tested starting at any actual upstream prefix.
    A diagonal report also has to withstand every observed cross binding. -/
def graphAnswer (P : PortMap) (s : Site (reader P) closedInputs) {g : GraphFor s.term}
    (pre : AG.GraphTrace (LampingReferenceFactor.initial s.term) g ss) : Prop :=
  ∃ k, CompleteMeetingKeys.key s.term s.state s.positive s.negative = some k ∧
    let family := graphReports P s.state.initialNet k pre
    BindingReportSupport.Selects family false ∨
      (BindingReportSupport.Selects family true ∧ ¬ BindingReportSupport.OffDiagonal family)

theorem graph_answer_iff (s : Site (reader P) closedInputs) {g : GraphFor s.term}
    (pre : AG.GraphTrace (LampingReferenceFactor.initial s.term) g ss) :
    graphAnswer P s pre ↔ ∃ d, s.allows d := by
  obtain ⟨k,named⟩ := CompleteKeyReference.names s
  have same : graphReports P s.state.initialNet k pre = CommRowSourceHistory.reports P s.term s.state.initialNet k :=
    funext fun _ => funext fun _ => propext (graph_reports_iff s.allowed pre)
  simp only [graphAnswer,named,Option.some.injEq,exists_eq_left',same]
  apply BindingReportSupport.coverage_iff.symm.trans
  exact exists_congr fun d => (CompleteKeyDecisions.at_key (D := reports P) (d := d) named).symm

def GraphCoverage (P : PortMap) : Prop := ∀ (s : Site (reader P) closedInputs) {g : GraphFor s.term} {ss}
  (pre : AG.GraphTrace (LampingReferenceFactor.initial s.term) g ss), graphAnswer P s pre

theorem coverage_iff (P : PortMap) :
    CommHistoryCompatibility.Coverage (CommRowSourceHistory.reports P) ↔ GraphCoverage P := by
  rw [← CommHistoryCompatibility.determined_iff]
  constructor
  · intro det s g ss pre
    obtain ⟨d,only⟩ := det s
    exact (graph_answer_iff s pre).mpr ⟨d,(only d).mpr rfl⟩
  · intro all s
    let pre := AG.GraphTrace.refl (LampingReferenceFactor.initial s.term)
    obtain ⟨d,hit⟩ := (graph_answer_iff s pre).mp (all s pre)
    obtain ⟨k,named⟩ := CompleteKeyReference.names s
    have chosen := (CompleteKeyDecisions.at_key named).mp hit
    refine ⟨d,fun b => ⟨?_,fun eq => eq ▸ hit⟩⟩
    intro other
    exact BindingReportSupport.unique chosen ((CompleteKeyDecisions.at_key named).mp other)

/-- A sufficient comparison at a particular native contact. One complete
    raw table accounts for the ambient routes. Every positive cross binding
    in any other raw report, even a partial one, must give a route through
    these same upstream fans. No other report has to be complete or to
    agree about empty cells. The indexed dispatcher supplies the answer. -/
theorem corridor_rule (s : Site (reader P) closedInputs) (q : LampingReportAgreement.Corridor s)
    (anchor : ∃ xs w, CompleteKeyReference.reader (CommRowSourceHistory.reports P)
      s.term s.state s.positive s.negative xs w ∧ (∀ i j, (w i j).isSome = true) ∧
        ∀ i j, BindingChoice.binding w i j ↔ LampingReportAgreement.passes q.pair q.paths i j)
    (covers : ∀ i j, LampingContextCoverage.Covers (LampingReportAgreement.outside q.pair q.paths)
      (q.graph.net.label q.pair.left.val).index (q.graph.net.label q.pair.right.val).index i j)
    (cross : ∀ ys z, CompleteKeyReference.reader (CommRowSourceHistory.reports P)
      s.term s.state s.positive s.negative ys z → ∀ i j, i ≠ j → BindingChoice.binding z i j →
        LampingReportAgreement.passes q.pair q.paths i j) :
    ∃ sc, AG.ExposureScheduling.computeControlPairSchema .fan .fan (q.graph.net.label q.pair.left.val).index
        (q.graph.net.label q.pair.right.val).index = some sc ∧
      AG.ExposureScheduling.OrientedControlSchemaFits sc .fan .fan
        (q.graph.net.label q.pair.left.val).index (q.graph.net.label q.pair.right.val).index ∧
      ∀ b, s.allows b ↔ LampingFanDispatch.decision sc = some b := by
  obtain ⟨xs,w,⟨k,named,raw⟩,total,aligned⟩ := anchor
  let bit := decide ((q.graph.net.label q.pair.left.val).index = (q.graph.net.label q.pair.right.val).index)
  have picked : BindingChoice.select w = some bit :=
    (LampingReportAgreement.one_table q.pair q.paths total aligned covers).trans (LampingFanDispatch.computed ..)
  have retained : reader P s.term s.state s.positive s.negative xs w := by
    refine ⟨k,named,raw,?_⟩
    intro ys z other i j h
    by_cases e : i = j
    · subst j
      have support := (((BindingChoice.select_eq_some_iff w bit).mp picked).2 bit).mpr rfl i i
      apply support.mp
      cases bit <;> cases i <;> rfl
    · exact (aligned i j).mpr (cross ys z ⟨k,named,other⟩ i j e h)
  have chosen : s.allows bit := ⟨xs,w,retained,picked⟩
  have only (b : Bool) : s.allows b ↔ bit = b :=
    ⟨fun other => BindingReportSupport.unique ((CompleteKeyDecisions.at_key named).mp chosen)
      ((CompleteKeyDecisions.at_key named).mp other),fun e => e ▸ chosen⟩
  have stable := (LampingReportAgreement.all_histories s retained picked).mp only
  exact (show LampingReportAgreement.Corresponds s q from
    ⟨⟨xs,w,retained,total,aligned⟩,covers,fun ys z rd ready => (stable ys z rd ready).trans (aligned false true)⟩).rule

/-- A certificate in the source syntax giving disjoint positive and negative
    duplication interfaces. It allows copying a lambda with captured variables. -/
def Separated (t : Term) : Prop := ∃ (Q : Type) (S : FrozenBetaSimulation.Interfaces Q) (ctx : Nat → Q) (k : Q),
  FrozenBetaSimulation.Typed S ctx t k ∧ ∀ i, S.pos i = 0 ∨ S.neg i = 0

/-- Membership depends only on the source syntax. Arbitrarily many closed
    discarded arguments may surround either kind of core. -/
inductive Covered : Term → Prop where
  | previous : FrozenExpansionTransfer.Covered t n → Covered t
  | separate : t.Closed → Separated t → Covered t
  | discard : Covered t → a.Closed → Covered (DiscardedSourceHistories.program t a)

theorem Covered.native (h : Covered t) : t.Closed ∧ ∃ n, ∀ o, FrozenExpansionTransfer.OrdinaryHalt o t n := by
  induction h with
  | previous old => exact ⟨old.closed,_,old.native⟩
  | separate ct typ =>
    obtain ⟨_,_,_,_,typed,apart⟩ := typ
    obtain ⟨n,_,all⟩ := FrozenBetaSimulation.ordinary_separated ct typed apart
    exact ⟨ct,n,all⟩
  | discard _ ca ih =>
    obtain ⟨ct,n,all⟩ := ih
    exact ⟨DiscardedArgumentReference.closed ct ca,_,fun o => FrozenExpansionTransfer.prepend_erased ct ca (all o)⟩

theorem Covered.halt (h : Covered t) (R : SourceTableSemantics.Reader) : FrozenHalt R t := by
  obtain ⟨_,_,all⟩ := h.native
  obtain ⟨fs,z,tr,stop,plain,_⟩ := all (FixedReference.oracle false)
  exact ⟨fs,z,FrozenExpansionTransfer.report_trace tr plain,
    (ReferenceCertificate.stopped_iff (FixedReference.oracle false) z).mpr ((ref_terminal_iff _ _).mpr stop)⟩

open FrozenBetaSimulation.LambdaSpine in
theorem captured_new (n : Nat) (several : 2 ≤ n) :
    Covered (captured n) ∧ ¬ ∃ b, FrozenExpansionTransfer.Covered (captured n) b :=
  ⟨.separate (captured_closed n) ⟨_,_,_,_,captured_typed n (fun _ => .x),captured_apart⟩,
    fun ⟨b,h⟩ => captured_outside_previous n several b h⟩

def OutsideExpansion (R : SourceTableSemantics.Reader) : Prop := ∀ {t u : Term},
  t.Closed → ¬ Covered t → t.nextBeta = some u → FrozenHalt R u → FrozenHalt R t

theorem expansion_iff (R : SourceTableSemantics.Reader) :
    LampingRemainingGoals.RemainingExpansion R ↔ OutsideExpansion R := by
  constructor
  · exact fun all _ _ ct outside => all ct (fun ⟨_,h⟩ => outside (.previous h))
  · intro rest t u ct _ step next
    by_cases witness : Covered t
    · exact witness.halt R
    · exact rest ct witness step next

/-- Remaining upstream and native obligations for this specific class of
    candidate reference meanings. The observer is fixed before the oracle. -/
theorem reference_iff (P : PortMap) (expose : TerminalGraph → V) (decode : V → AddressReadback.Query) :
    let obs := (reading decode).observe (expose ∘ retained)
    (∃ o, Represents (reader P) closedInputs o ∧ ReferenceAdequate (SourceTableReference.paired (reader P)) o obs) ↔
      GraphCoverage P ∧ Certifies (reports P) expose decode ∧ OutsideExpansion (reader P) := by
  apply (CommHistoryCompatibility.reference_iff (CommRowSourceHistory.reports P) expose decode).trans
  exact and_congr (coverage_iff P) (and_congr_right fun _ => expansion_iff (reader P))

/-- With only the visible part of the terminal graph fixed, a single decoder
    exists precisely when every accepted halt has an endpoint and equal visible
    graphs agree on their shared syntax addresses, including variable indices.
    A globally normal AG graph supplies an endpoint by normal-form reflection. -/
theorem reference_decoder_iff (P : PortMap) (expose : TerminalGraph → V) :
    (∃ decode : V → AddressReadback.Query, ∃ o, Represents (reader P) closedInputs o ∧
      ReferenceAdequate (SourceTableReference.paired (reader P)) o ((reading decode).observe (expose ∘ retained))) ↔
      GraphCoverage P ∧ LampingNormalEndpoint.HasEndpoints (reports P) ∧
        LampingNormalEndpoint.AgreeOnAddresses (reports P) expose ∧ OutsideExpansion (reader P) := by
  constructor
  · rintro ⟨decode, oracle⟩
    obtain ⟨fans, cert, progress⟩ := (reference_iff P expose decode).mp oracle
    obtain ⟨ends, agree⟩ := (LampingNormalEndpoint.decoder_iff (reports P) expose).mp ⟨decode, cert⟩
    exact ⟨fans, ends, agree, progress⟩
  · rintro ⟨fans, ends, agree, progress⟩
    obtain ⟨decode, cert⟩ := (LampingNormalEndpoint.decoder_iff (reports P) expose).mpr ⟨ends, agree⟩
    exact ⟨decode, (reference_iff P expose decode).mpr ⟨fans, cert, progress⟩⟩

/-- The same graph criterion specializes the public implementation problem.
    The measured native work and the correspondence of each paid physical
    commit stay attached to the given implementation and bound. -/
theorem candidate_iff (P : PortMap) (expose : TerminalGraph → V) (decode : V → AddressReadback.Query)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    let R := reader P
    let obs := (reading decode).observe (expose ∘ retained)
    (∃ o, Represents R closedInputs o ∧ MeetsSpec (SourceTableReference.paired R) o B I phys F obs) ↔
      (GraphCoverage P ∧ Certifies (reports P) expose decode ∧ OutsideExpansion R) ∧
      SourceTableProblem.Work R B F ∧ ∃ o, Represents R closedInputs o ∧ ∃ sim : Refinement o B phys obs,
        (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
        (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  apply (LampingRemainingGoals.candidate_iff (reports P) expose decode B I phys F).trans
  apply and_congr_left
  intro _
  apply and_congr _ (and_congr_right fun _ => expansion_iff (reader P))
  exact LampingReportAgreement.determined_iff.symm.trans
    ((CommHistoryCompatibility.determined_iff (CommRowSourceHistory.reports P)).trans (coverage_iff P))

section Mixed
open GroupedSelfLive (src meeting script)
open CommHistoryCompatibility (mixedKey)
open OmegaCommHistories (base)

/-- A single projection witnesses both conflicting cuts of this six-step
    contact. Every later graph rechecks the *same two marked tables* using
    this projection extended by the same history for both. -/
theorem mixed_common (pre : AG.GraphTrace (LampingReferenceFactor.initial src) g ss) :
    ∃ (short long : FanJointWitness.Cells), BindingChoice.select short = some true ∧
      BindingChoice.select long = some false ∧
      ∃ (z : GraphFor src) (ds : List AG.Schema) (b : LTerm)
        (whole : Lambda.ParallelHistory (sourceLabel src).erase b.erase),
        AG.GraphTrace g z ds ∧ Audit [script true,script false] z (ss ++ ds) b whole ∧
        Report z whole base GroupedSelfLive.start.net mixedKey (script true) short ∧
        Report z whole base GroupedSelfLive.start.net mixedKey (script false) long ∧
        ∀ {last ts}, AG.GraphTrace z last ts → ∃ (label : LTerm) (after : Lambda.ParallelHistory b.erase label.erase),
          AG.LabelledGraphProjection z last (.inl ()) ts b label after ∧
          Report last (whole.append after) base GroupedSelfLive.start.net mixedKey (script true) short ∧
          Report last (whole.append after) base GroupedSelfLive.start.net mixedKey (script false) long := by
  obtain ⟨short,sr,sp⟩ := CommHistoryCompatibility.mixed_report true
  obtain ⟨long,lr,lp⟩ := CommHistoryCompatibility.mixed_report false
  obtain ⟨z,ds,b,whole,go,_,audit,every⟩ := CommHistoryLamping.common GroupedSelfLive.closed pre [script true,script false]
  have both {h ts a hist} (ok : Audit [script true,script false] h ts a hist) :=
    And.intro ((ok.reports_iff GroupedSelfLive.closed (ys := script true) (by simp) (List.prefix_refl _)).mp sr)
      ((ok.reports_iff GroupedSelfLive.closed (ys := script false) (by simp) (List.prefix_refl _)).mp lr)
  refine ⟨short,long,sp,lp,z,ds,b,whole,go,audit,(both audit).1,(both audit).2,?_⟩
  intro last ts later
  obtain ⟨label,after,extended,next⟩ := every later
  exact ⟨label,after,extended,both next⟩

end Mixed
end S8S10.PortOrigin.LampingCommCriterion
