import S8S10.ProducerEventFamilies
import S8S10.ProducerPortFamilyExamples
import S8S10.ProducerShellNative

namespace S8S10.PortOrigin.ProducerEventFamilyExamples

open Source (openSource)
open Schedule (Steps Trace)
open CompleteMeetingKeys (key Key)
open CompleteKeyTraceExample.OpenBinding (firstName)
open ProducerEventFamilies (reports)
open CompleteKeyReference (reader)
open SourceTableSemantics (Justifies Fires)
open ProducerShellFrontier (firstKey)
open ReferenceExamples (omega)
open OmegaAuditedOrigins (seed g Shape Names)
open BindingChoice (select)

private theorem at_name (id : key t r p n = some nm) (initial : r.initialNet = input) :
    reader rel t r p n xs w ↔ rel t input nm xs w := by
  simp only [reader,id,initial,Option.some.injEq,exists_eq_left']

private theorem retained (id : key t r p n = some nm) (initial : r.initialNet = input)
    (off : ProducerEventFamilies.enabled t input nm = false) :
    reader reports t r p n xs w ↔ reader ProducerPortFamilies.reports t r p n xs w := by
  rw [at_name id initial,at_name id initial]
  exact ProducerEventFamilies.old_pair off

/-- The new reader returns the same ordered lexical marks on every legal
    source script, also when the two sides are saved at different times. -/
theorem open_reports (pre : Steps (RefStep o) len PortOrigin.Trace.openStart r)
    (id : key openSource r p n = some firstName) :
    reader reports openSource r p n xs w ↔ SocketRowHistory.reports SocketRowHistory.At
      openSource PortOrigin.Trace.openStart.net BinaryCopyExamples.openKey xs w := by
  have off := ProducerEventFamilies.old_shell (Option.isSome_iff_exists.mpr ⟨_,ProducerShellExamples.open_tickets.2⟩)
  exact (retained id (RefState.initialNet_of_steps pre) off).trans (ProducerPortFamilyExamples.open_reports pre id)

theorem open_first_reports (pre : Steps (RefStep o) len PortOrigin.Trace.openStart r)
    (first : PortOrigin.Trace.NoEarlierFan r) (live : HistoryOracle.LiveFan r p n) :
    reader reports openSource r p n xs w ↔ SocketRowHistory.reports SocketRowHistory.At
      openSource PortOrigin.Trace.openStart.net BinaryCopyExamples.openKey xs w := by
  obtain ⟨nm,id⟩ := CompleteMeetingKeys.total OpenPlacementResult.closed pre live
  obtain ⟨_,base,_,⟨_,old,canonical⟩,_,_⟩ := OpenSourceTable.first_read pre first live OpenLocalHistory.orders_expose.1
  have raw : ProducerBindingTransport.key r p n = some BinaryCopyExamples.openKey :=
    old.trans (canonical.symm.trans (Option.some_get _).symm)
  have names := (CompleteMeetingKeys.old_key_eq id).symm.trans raw
  simp only [SourcePlacementRecovery.placement,base] at names
  obtain ⟨_,neg⟩ := ProducerShellPorts.tickets_at names BinaryCopyExamples.open_native
  have off := ProducerEventFamilies.old_shell (Option.isSome_iff_exists.mpr ⟨_,neg⟩)
  exact (retained id base off).trans (ProducerPortFamilyExamples.open_first_reports pre first live)

theorem repeat_reports (pre : Steps (RefStep o) len RepeatedTrace.initial r)
    (id : CompleteRepeatedCalls.Named r p n c) :
    reader reports RepeatedSource.source r p n xs w ↔ SocketRowHistory.reports SocketRowHistory.At
      RepeatedSource.source RepeatedTrace.initial.net (BinaryCopyExamples.repKey c) xs w := by
  have off := ProducerEventFamilies.old_shell (Option.isSome_iff_exists.mpr ⟨_,(ProducerShellExamples.repeat_tickets c).2⟩)
  exact (retained id (RefState.initialNet_of_steps pre) off).trans (ProducerPortFamilyExamples.repeat_reports pre id)

theorem staggered (pre : Steps (RefStep o) len PortOrigin.Trace.openStart r)
    (id : key openSource r p n = some firstName) :
    (∃ w, reader reports openSource r p n OpenLocalHistory.staggered w ∧ select w = some false) ∧
    ∀ n : Fin (OpenLocalHistory.staggered.length + 1),
      ((FiniteSourceHistory.run (FiniteSourceHistory.initial openSource) (OpenLocalHistory.staggered.take n.val)).map fun s =>
        (LambdaSocketRows.locate openSource s BinaryCopyExamples.openTickets false).isSome &&
        (LambdaSocketRows.locate openSource s BinaryCopyExamples.openTickets true).isSome) = some false := by
  obtain ⟨⟨w,seen⟩,apart⟩ := SocketRowExposures.staggered
  exact ⟨⟨w,(open_reports pre id).mpr seen,BinaryCopyExamples.open_select seen⟩,apart⟩

theorem open_first (pre : Steps (RefStep o) len PortOrigin.Trace.openStart r)
    (first : PortOrigin.Trace.NoEarlierFan r) (live : HistoryOracle.LiveFan r p n) :
    Justifies (reader reports) openSource r p n b ↔ b = false := by
  simpa only [Justifies,open_first_reports pre first live,ProducerPortFamilyExamples.open_first_reports pre first live]
    using (ProducerPortFamilyExamples.open_first (b := b) pre first live)

theorem repeat_choice (pre : Steps (RefStep o) len RepeatedTrace.initial r)
    (id : CompleteRepeatedCalls.Named r p n c) :
    Justifies (reader reports) RepeatedSource.source r p n b ↔ b = true := by
  simpa only [Justifies,repeat_reports pre id,ProducerPortFamilyExamples.repeat_reports pre id]
    using (ProducerPortFamilyExamples.repeat_choice (b := b) pre id)

private theorem legs (named : Names nm s) :
    ProducerOperandPorts.oldTree omega g nm.1 = some s.producers.1 ∧
    ProducerOperandPorts.oldTree omega g nm.2 = some s.producers.2 := by
  obtain ⟨p,hp,rest⟩ := Option.bind_eq_some_iff.mp named
  obtain ⟨n,hn,eq⟩ := Option.bind_eq_some_iff.mp rest
  have eq : (p,n) = s.producers := Option.some.inj eq
  exact ⟨hp.trans (congrArg some (congrArg Prod.fst eq)),hn.trans (congrArg some (congrArg Prod.snd eq))⟩

private theorem output_no_request {tree : TotalProducerHistory.Tree CompiledSiteNames.Name}
    (found : ProducerOperandPorts.oldTree t input tree = some (.output a slot l r)) :
    ProducerForkPorts.request t input tree = none := by
  cases tree with
  | output => rfl
  | input name =>
    obtain ⟨⟨id,tag⟩,_,hit⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,bad,_⟩ := SocketCausality.base_input hit
    contradiction

private theorem crossing_zero (initial : r.initialNet = g) (id : key omega r p n = some firstKey) :
    reader reports omega r p n xs w ∧ select w = some b ↔
      xs = [[]] ∧ w = OmegaGenerationReport.crossingRows 0 ∧ b = false := by
  have off := ProducerEventFamilies.old_fork (Option.isSome_iff_exists.mpr ⟨_,ProducerForkPorts.first_request⟩)
  rw [retained id initial off]
  exact ProducerPortFamilyExamples.crossing_script initial id

private theorem crossing_after {k : Nat} (named : Names nm (.crossing (k+1)))
    (negative : ProducerShellPorts.fromTree omega g false nm.2 = none) :
    reports omega g nm xs w ∧ select w = some b ↔
      xs = OmegaGenerationReport.steps (k+2) ∧ w = OmegaGenerationReport.crossingRows (k+1) ∧ b = false := by
  have shape : ProducerCrossingPorts.Names allLAPP nm (k+1) := legs named
  have req := output_no_request shape.2
  have operand : ProducerOperandPorts.recognized omega g false nm.2 = false := by
    simp only [ProducerOperandPorts.recognized,shape.2,Option.any_some]
    rfl
  have bounds := ProducerCrossingPorts.accepts_crossing shape
  have enabled : ProducerEventFamilies.enabled omega g nm = true := by
    simp [ProducerEventFamilies.enabled,negative,req,operand,bounds]
  exact (ProducerEventFamilies.crossing_pair enabled).trans (ProducerCrossingPorts.selected_report_iff shape)

private theorem operand {k : Nat} {c : Bool} (named : Names nm (.operand k c))
    (pos : ProducerShellPorts.fromTree omega g true nm.1 = none)
    (neg : ProducerShellPorts.fromTree omega g false nm.2 = none) :
    reports omega g nm xs w ∧ select w = some b ↔
      xs = OmegaGenerationReport.steps (k+1) ∧ w = OmegaGenerationReport.frozenRows k c c ∧ b = true := by
  have shape : ProducerOperandPorts.Names allLAPP nm k c c := legs named
  have req := output_no_request shape.2
  have off := ProducerEventFamilies.old_operand (ProducerOperandPorts.recognized_operands shape).2
  rw [ProducerEventFamilies.old_pair off,ProducerPortFamilies.operand_pair pos neg req]
  constructor
  · rintro ⟨seen,pick⟩
    obtain ⟨path,rows,bit,_⟩ := ProducerOperandPorts.selected_report shape seen pick
    exact ⟨path,rows,bit⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨ProducerOperandPorts.frozen_rows shape,by cases c <;> rfl⟩

private theorem no_shell {id : Nat} (positive : Bool) (init_ : r.initialNet = input)
    (vertex : CompleteMeetingKeys.vertex t r id (if positive then .dupPos else .dupNeg) = some nm)
    (tree : ProducerOperandPorts.oldTree t input nm = some (.output a slot x y)) (other : a.positive ≠ .lam) :
    ProducerShellPorts.fromTree t input positive nm = none := by
  subst input
  cases read : ProducerShellPorts.fromTree t r.initialNet positive nm with
  | none => rfl
  | some marks =>
    obtain ⟨u,where_,front⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj (tree.symm.trans where_)
    have extracted := (CompleteMeetingKeys.legacy_eq vertex).trans tree
    exact (other (ProducerShellNative.front_action positive
      (SocketCausality.feasible_of_extract extracted) front).1).elim

/-- A COMM output supplies the returning fork after every positive number
    of self-applications. The actual producing action excludes an old shell. -/
theorem crossing_report {k : Nat} (pre : Steps (RefStep o) len seed r)
    (id : key omega r p n = some nm) (named : Names nm (.crossing (k+1))) :
    reader reports omega r p n xs w ∧ select w = some b ↔
      xs = OmegaGenerationReport.steps (k+2) ∧ w = OmegaGenerationReport.crossingRows (k+1) ∧ b = false := by
  have init_ := RefState.initialNet_of_steps pre
  rw [at_name id init_]
  apply crossing_after named
  exact no_shell false init_ (CompleteMeetingKeys.key_iff.mp id).2 (legs named).2 (by decide)

/-- At a frozen operand of any generation the positive producer is a COMM
    output and the negative producer is a LAPP-copy output. The ordered
    source occurrences determine the diagonal at every such native prefix. -/
theorem operand_report (pre : Steps (RefStep o) len seed r)
    (id : key omega r p n = some nm) (named : Names nm (.operand k c)) :
    reader reports omega r p n xs w ∧ select w = some b ↔
      xs = OmegaGenerationReport.steps (k+1) ∧ w = OmegaGenerationReport.frozenRows k c c ∧ b = true := by
  have init_ := RefState.initialNet_of_steps pre
  rw [at_name id init_]
  apply operand named
  · exact no_shell true init_ (CompleteMeetingKeys.key_iff.mp id).1 (legs named).1 (by decide)
  · exact no_shell false init_ (CompleteMeetingKeys.key_iff.mp id).2 (legs named).2 (by decide)

private def firstNamed (c : SourceHistoryJoin.Contact) : Bool :=
  if OmegaAuditedOrigins.recognize c == some (.crossing 0) then
    key omega c.state c.positive c.negative == some firstKey
  else true

private def agrees (c : SourceHistoryJoin.Contact) : Bool :=
  (OmegaAuditedOrigins.recognize c).any fun s => s.choice == some c.answer

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem first_and_choices :
    OmegaAuditedOrigins.contacts.all firstNamed = true ∧ OmegaAuditedOrigins.contacts.all agrees = true := by
  decide +kernel

theorem selected_shape (pre : Steps (RefStep o) len seed r) (id : key omega r p n = some nm)
    (named : Names nm s) (initial : s = .crossing 0 → nm = firstKey) :
    reader reports omega r p n xs w ∧ select w = some b ↔
      xs = s.script ∧ w = s.rows ∧ s.choice = some b := by
  cases s with
  | crossing k =>
    cases k with
    | zero =>
      obtain rfl := initial rfl
      rw [crossing_zero (RefState.initialNet_of_steps pre) id]
      change (_ ∧ _ ∧ b = false) ↔ (_ ∧ _ ∧ (some false : Option Bool) = some b)
      simp only [Option.some.injEq,eq_comm (a := false) (b := b)]
      rfl
    | succ k =>
      rw [crossing_report pre id named]
      change (_ ∧ _ ∧ b = false) ↔ (_ ∧ _ ∧ (some false : Option Bool) = some b)
      simp only [Option.some.injEq,eq_comm (a := false) (b := b)]
      rfl
  | operand k c =>
    rw [operand_report pre id named]
    have picked : (Shape.operand k c).choice = some true := by cases c <;> rfl
    simp only [picked,Option.some.injEq,eq_comm (a := true) (b := b),Shape.script,Shape.rows]

/-- Each of the nine audited names carries its exact selectable script and
    four marked lists on every native prefix exposing that complete name. -/
theorem nine_reports (member : s ∈ OmegaAuditedOrigins.nine) :
    ∃ (nm : Key) (c : SourceHistoryJoin.Contact), c ∈ OmegaAuditedOrigins.contacts ∧
      OmegaAuditedOrigins.recognize c = some s ∧ key omega c.state c.positive c.negative = some nm ∧
      ∀ {o len r p n}, Steps (RefStep o) len seed r → key omega r p n = some nm → ∀ xs w b,
        (reader reports omega r p n xs w ∧ select w = some b ↔
          xs = s.script ∧ w = s.rows ∧ s.choice = some b) := by
  obtain ⟨_,⟨c,hc,_,read⟩,_⟩ := OmegaAuditedOrigins.all_schedules member
  obtain ⟨nm,id,named⟩ := OmegaAuditedOrigins.recognized hc read
  refine ⟨nm,c,hc,read,id,fun pre here _ _ _ => selected_shape pre here named ?_⟩
  rintro rfl
  simpa [firstNamed,read,id] using List.all_eq_true.mp first_and_choices.1 c hc

theorem audited_name (c : SourceHistoryJoin.Contact) (hc : c ∈ OmegaAuditedOrigins.contacts) :
    ∃ s nm, OmegaAuditedOrigins.recognize c = some s ∧ key omega c.state c.positive c.negative = some nm ∧
      Names nm s ∧ (s = .crossing 0 → nm = firstKey) ∧ s.choice = some c.answer := by
  obtain ⟨s,read,bit⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp first_and_choices.2 c hc)
  obtain ⟨nm,id,named⟩ := OmegaAuditedOrigins.recognized hc read
  refine ⟨s,nm,read,id,named,?_,beq_iff_eq.mp bit⟩
  rintro rfl
  simpa [firstNamed,read,id] using List.all_eq_true.mp first_and_choices.1 c hc

private theorem contact (c : SourceHistoryJoin.Contact) (hc : c ∈ OmegaAuditedOrigins.contacts) :
    ∀ b, Justifies (reader reports) omega c.state c.positive c.negative b ↔ c.answer = b := by
  obtain ⟨s,nm,_,id,named,initial,agree⟩ := audited_name c hc
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached (seed := seed) .nil (OmegaPrefixReplay.conservative_trace 24) c hc
  intro b
  constructor
  · rintro ⟨xs,w,seen,pick⟩
    exact Option.some.inj (agree.symm.trans ((selected_shape pre id named initial).mp ⟨seen,pick⟩).2.2)
  · rintro rfl
    exact ⟨_,_,(selected_shape pre id named initial).mpr ⟨rfl,rfl,agree⟩⟩

theorem twenty_four_steps : Trace (Fires (reader reports) omega) OmegaAuditedOrigins.frames seed OmegaAuditedOrigins.stop := by
  apply SourceTableSemantics.realize (OmegaPrefixReplay.conservative_trace 24)
  exact fun c mem => (contact c mem c.answer).mpr rfl

theorem checked : CompleteKeyTraceCoverage.Checked reports allLAPP omega OmegaAuditedOrigins.frames := by
  intro nm d mem b
  obtain ⟨front,f,tail,r,u,split,prior,step,_,ev⟩ := TotalProducerPolicy.event_in_trace
    (g := g) (base := CompiledSiteNames.seed allLAPP omega) (OmegaPrefixReplay.conservative_trace 24) mem
  have init_ := RefState.initialNet_of_steps prior.steps
  obtain ⟨ac,id⟩ := (SourceTraceDecisions.event_iff init_).mp ev
  have bit : f.action.pairing = some d := by rw [ac]; rfl
  let c : SourceHistoryJoin.Contact := ⟨r,f.positiveId,f.negativeId,d⟩
  have hc : c ∈ OmegaAuditedOrigins.contacts := by
    change c ∈ TraceSourceJoin.contacts [] OmegaAuditedOrigins.frames
    change OmegaAuditedOrigins.frames = front ++ f :: tail at split
    rw [split,ProducerScheduleCoverage.contacts_append]
    apply List.mem_append_right
    have history : front.reverse ++ [] = r.past := (FixedReference.past_of_trace prior).symm
    have start : f.before = r.net := by cases step; rfl
    have state : (⟨f.before,front.reverse ++ []⟩ : RefState) = r := by rw [history,start]
    simp [TraceSourceJoin.contacts,bit,c]
    exact Or.inl (by simpa using state.symm)
  rw [← init_,← CompleteKeyDecisions.at_key id]
  exact contact c hc b

theorem fixed_twenty_four_steps : Trace (RefFire (CompleteKeyDecisions.fixed reports allLAPP omega))
    OmegaAuditedOrigins.frames seed OmegaAuditedOrigins.stop :=
  SourceTraceDecisions.replay (by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped])
    (OmegaPrefixReplay.conservative_trace 24) checked

end S8S10.PortOrigin.ProducerEventFamilyExamples
