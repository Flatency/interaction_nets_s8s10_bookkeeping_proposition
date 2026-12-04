import S8S10.LampingReportAgreement
import S8S10.CompletePortLamping
import S8S10.LampingBindingCursor
import S8S10.HistoricalPinWindows
import S8S10.VisibleTerminalReference

namespace S8S10.PortOrigin.LampingPublicCriterion

open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Contract decorated)
open CompleteKeyLampingStandard (EndsAtNeeded)
open ReachableSourceReference (Represents closedInputs ExpansionClosed)
open LampingProjection (LampingResult)
open SourceTableSemantics (Fires)
open VisibleTerminalReference (Reading Halt)
open LampingReportAgreement (StableBindings)

abbrev TerminalGraph := Graph (TotalProducerPolicy.Node CompiledSiteNames.Name)

/-- Keep the producer tree of each remaining cell. The graph quotient forgets
    node identifiers and wire-list order. A reader receives only a projection
    of this graph. Reconstructing its labels here is proof-side accounting. -/
def retained (r : RefState) : TerminalGraph :=
  graphOf (TotalProducerPolicy.decorate r.net (fun i a =>
    r.source?.bind fun t => CompleteMeetingKeys.vertex t r i a))

theorem retained_on_prefix (ct : t.Closed)
    (pre : Schedule.Trace (Fires (reader D) t) fs (refInit A t) r) :
    retained r = decorated A t r := by
  obtain ⟨o,raw⟩ := FiniteNativeReplay.fixed pre
  simp only [retained,RefState.source_of_steps ct raw.steps,Option.bind_some,
    CompleteMeetingKeys.vertex,SourcePlacementRecovery.placement,RefState.initialNet_of_steps raw.steps]
  rfl

/-- A raw whole-net halt whose actual fan decisions have source evidence. -/
abbrev accepted (D : Reports) (h : Halt) : Prop :=
  Schedule.Trace (Fires (reader D) h.term) h.frames (refInit h.placement h.term) h.last

def normalHalts (D : Reports) : Prop :=
  ∀ h : Halt, accepted D h → ∃ v, LampingResult h.term v

/-- Equal displayed terminal graphs must agree on the upstream normal form,
    including when the two native executions start at different source terms. -/
def separates (D : Reports) (expose : TerminalGraph → V) : Prop :=
  ∀ h j : Halt, accepted D h → accepted D j →
    expose (retained h.last) = expose (retained j.last) →
    ∀ {v w}, LampingResult h.term v → LampingResult j.term w → v = w

private theorem accepted_iff (rep : Represents (reader D) closedInputs o) (h : Halt) :
    accepted D h ↔ h.accepted o :=
  (rep h.closed h.frames h.last).symm.trans h.accepted_iff.symm

private theorem terminal_sound (rep : Represents (reader D) closedInputs o) :
    EndsAtNeeded D obs ↔ LampingReferenceTraces.TerminalSound o obs := by
  constructor
  · intro ends t A k r ct path stop
    obtain ⟨fs,tr,_⟩ := path.labels
    obtain ⟨has,v,read,eq⟩ := ends ct ⟨(rep ct fs r).mp tr,(ref_terminal_iff _ _).mp stop⟩
    exact ⟨v,read,(NeededResultSpec.graph_result_iff ct).mpr ⟨has,eq⟩⟩
  · intro sound A t fs r ct halt
    obtain ⟨v,read,result⟩ := sound ct ((rep ct fs r).mpr halt.1).steps ((ref_terminal_iff _ _).mpr halt.2)
    obtain ⟨has,eq⟩ := (NeededResultSpec.graph_result_iff ct).mp result
    exact ⟨has,v,read,eq⟩

private theorem terminal_readers (rep : Represents (reader D) closedInputs o) (expose : TerminalGraph → V) :
    (∃ read : Reading V, EndsAtNeeded D (read.observe (expose ∘ retained))) ↔
      normalHalts D ∧ separates D expose := by
  calc
    _ ↔ ∃ read : Reading V, LampingReferenceTraces.TerminalSound o (read.observe (expose ∘ retained)) :=
      exists_congr fun _ => terminal_sound rep
    _ ↔ _ := (VisibleTerminalReference.observer_iff _ o).trans (by
      simp only [normalHalts,separates,VisibleTerminalReference.NormalHalts,
        VisibleTerminalReference.Separates,accepted_iff rep,Function.comp_apply])

/-- Fix D and the visible portion of the reference terminal graph before
    considering any physical BK. Neither an oracle nor a decoder is an
    argument to the four conditions on the right. -/
theorem contract_iff (D : Reports) (expose : TerminalGraph → V) :
    (∃ read : Reading V, Contract D (read.observe (expose ∘ retained))) ↔
      StableBindings (reader D) closedInputs ∧ normalHalts D ∧ separates D expose ∧
      ExpansionClosed (reader D) := by
  have oracle (stable : StableBindings (reader D) closedInputs) : ∃ o, Represents (reader D) closedInputs o :=
    (ReachableSourceReference.exists_iff (fun ct => ct)).mpr (LampingReportAgreement.determined_iff.mpr stable)
  constructor
  · rintro ⟨read,spec⟩
    obtain ⟨stable,ends,expands⟩ := (LampingReportAgreement.contract_iff ..).mp spec
    obtain ⟨o,rep⟩ := oracle stable
    obtain ⟨normal,sep⟩ := (terminal_readers rep expose).mp ⟨read,ends⟩
    exact ⟨stable,normal,sep,expands⟩
  · rintro ⟨stable,normal,sep,expands⟩
    obtain ⟨o,rep⟩ := oracle stable
    obtain ⟨read,ends⟩ := (terminal_readers rep expose).mpr ⟨normal,sep⟩
    exact ⟨read,(LampingReportAgreement.contract_iff ..).mpr ⟨stable,ends,expands⟩⟩

/-- Every admissible reading of this view agrees on every actual halt. -/
theorem reading_on_halt {expose : TerminalGraph → V} {read : Reading V}
    (spec : Contract D (read.observe (expose ∘ retained))) (ct : t.Closed)
    (halt : CompleteKeySpecification.Halt D A t fs r) :
    read.denotes (expose (decorated A t r)) v ↔ LampingResult t v := by
  obtain ⟨w,observed,normal⟩ := spec.sound ct halt
  change read.denotes (expose (retained r)) w at observed
  rw [retained_on_prefix ct halt.1] at observed
  rw [LampingProjection.lampingResult_iff ct]
  exact ⟨fun seen => (read.unique observed seen) ▸ normal,fun nf => (normal.unique nf) ▸ observed⟩

/-- For a fixed arm interpretation, the upstream binding-loop and the source
    lexical presentations have the same criterion. This leaves the actual
    S8S10 arm interpretation and its reachable coverage as obligations. -/
theorem port_map (P : CompletePortLamping.PortMap) (expose : TerminalGraph → V) :
    (∃ read : Reading V, Contract (CompletePortLamping.graphReports P) (read.observe (expose ∘ retained))) ↔
      let D := CompletePortLamping.sourceReports P
      StableBindings (reader D) closedInputs ∧ normalHalts D ∧ separates D expose ∧
      ExpansionClosed (reader D) :=
  (exists_congr fun _ => CompletePortLamping.reference_iff P _).trans (contract_iff _ expose)

open CompletePortLamping (Ports PortMap ports lexical entries table sourceReports)
open Source (Addr)
open Development (Marked)

/-- Each arm has the same definedness and accepts the same actual binding
    pairs. Its answers on address pairs that are not wires are immaterial. -/
def sameArms (wire : Addr → Addr → Prop) (p q : Ports) : Prop :=
  let agree := fun (a b : Addr → Addr → Bool) => ∀ v owner, wire v owner → a v owner = b v owner
  (∀ i, Option.Rel agree (p.positive i) (q.positive i)) ∧
  (∀ j, Option.Rel agree (p.negative j) (q.negative j))

theorem sameArms_iff_loops {N B W : Type} [Lamping.Graph.FiniteNames N]
    [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    {g : Lamping.Graph.Net Lamping.AG.signature N B W} {root : B} {s : Marked} {p q : Ports}
    (matchesTerm : Lamping.AG.Matches g root (LampingProjection.encode s.erase)) :
    sameArms (lexical s) p q ↔
      sameArms (fun v a => ∃ es, LampingBindingCursor.LexicalLoop g root v a es) p q := by
  rw [show lexical s = _ from funext fun v => funext fun a =>
    propext (LampingBindingCursor.binding_iff (v := v) (owner := a) matchesTerm)]

private theorem same_entries {s : Marked} {wire : Addr → Addr → Prop}
    (left : ∀ v a, wire v a → l v a = l' v a) (right : ∀ v a, wire v a → r v a = r' v a) :
    entries s wire l r = entries s wire l' r' := by
  classical
  unfold entries
  apply congrArg (fun f => (FiniteSourceHistory.addresses s).flatMap f)
  funext v
  apply congrArg (fun f => (FiniteSourceHistory.addresses s).filterMap f)
  funext a
  by_cases edge : wire v a
  · rw [left v a edge,right v a edge]
  · simp [edge]

theorem tables_eq (s : Marked) (arms : sameArms wire p q) : table s wire p = table s wire q := by
  funext i j
  have plus := arms.1 i
  have minus := arms.2 j
  unfold table
  generalize p.positive i = a, q.positive i = b at plus ⊢
  generalize p.negative j = x, q.negative j = y at minus ⊢
  cases plus with
  | none => rfl
  | some agree =>
    cases minus with
    | none => rfl
    | some agree' => exact congrArg some (same_entries agree agree')

/-- An ordinary source cut may lie inside a family round. The graph test
    may extend any upstream prefix and recover the old cut through residuals. -/
theorem same_cut_checks (ct : t.Closed) (c : CofinalPortResiduals.Cut t)
    (arms : sameArms (lexical c.term) p q) :
    HistoricalPinWindows.Checks c (fun wire => table c.term wire p) w ↔
      HistoricalPinWindows.Checks c (fun wire => table c.term wire q) w := by
  rw [HistoricalPinWindows.checks_iff ct,HistoricalPinWindows.checks_iff ct,tables_eq c.term arms]

/-- Compare two independently defined arm interpretations at reachable native
    producers. Quantify over legal finite source cuts, also on divergent inputs.
    This sufficient certificate inspects port memberships before a patch is chosen. -/
def portAgreement (P Q : PortMap) : Prop :=
  ∀ c : SourceDecisionView.Site (reader (sourceReports P)) closedInputs, ∀ {k xs s},
    CompleteMeetingKeys.key c.term c.state c.positive c.negative = some k →
    FiniteSourceHistory.run (FiniteSourceHistory.initial c.term) xs = some s →
    sameArms (lexical s) (ports P c.term c.state.initialNet k xs s) (ports Q c.term c.state.initialNet k xs s)

theorem same_decisions (arms : portAgreement P Q) :
    ReachablePortAgreement.Same (reader (sourceReports P)) (reader (sourceReports Q)) closedInputs := by
  intro c d
  obtain ⟨k,name⟩ := CompleteKeyReference.names c
  change SourceTableSemantics.Justifies _ _ _ _ _ d ↔ SourceTableSemantics.Justifies _ _ _ _ _ d
  rw [CompleteKeyDecisions.at_key name,CompleteKeyDecisions.at_key name]
  apply exists_congr
  intro xs
  apply exists_congr
  intro w
  apply and_congr_left
  intro _
  exact exists_congr fun s => and_congr_right fun ran => by rw [tables_eq s (arms c name ran)]

/-- Either arm interpretation can be used as the graph-based benchmark for
    the very same candidate and cost bound. -/
theorem candidate_iff (arms : portAgreement P Q) (o : Oracle) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    let check := fun D => Represents (reader D) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader D)) o B I phys F obs
    check (CompletePortLamping.graphReports P) ↔ check (CompletePortLamping.graphReports Q) :=
  (CompletePortLamping.implementation_iff P o obs B I phys F).trans
    ((ReachablePortAgreement.implementation (same_decisions arms)).trans
      (CompletePortLamping.implementation_iff Q o obs B I phys F).symm)

end S8S10.PortOrigin.LampingPublicCriterion
