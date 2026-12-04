import S8S10.ProducerPortFamilies
import S8S10.ProducerPortReference
import S8S10.ProducerShellExamples

namespace S8S10.PortOrigin.ProducerPortFamilyExamples

open Source (openSource Addr)
open Schedule (Steps Trace)
open CompleteMeetingKeys (key Key)
open CompleteKeyTraceExample.OpenBinding (firstName)
open ProducerPortFamilies (reports)
open CompleteKeyReference (reader)
open SourceTableSemantics (Justifies Fires)
open ProducerShellFrontier (firstKey operandKey)
open ReferenceExamples (omega)
open OmegaAuditedOrigins (seed g)
open OmegaPrefixReplay (conservative)
open BindingChoice (select)

private theorem at_name (id : key t r p n = some nm) (initial : r.initialNet = input) :
    reader rel t r p n xs w ↔ rel t input nm xs w := by
  simp only [reader,id,initial,Option.some.injEq,exists_eq_left']

/-- At the two native shell pairs, the uniform reader returns the saved
    marked rows, in order, for every source script. -/
theorem open_reports (pre : Steps (RefStep o) len PortOrigin.Trace.openStart r)
    (id : key openSource r p n = some firstName) :
    reader reports openSource r p n xs w ↔
      SocketRowHistory.reports SocketRowHistory.At openSource PortOrigin.Trace.openStart.net BinaryCopyExamples.openKey xs w := by
  have shell : reader reports openSource r p n xs w ↔ reader ProducerShellRows.reports openSource r p n xs w := by
    rw [at_name id (RefState.initialNet_of_steps pre),at_name id (RefState.initialNet_of_steps pre)]
    exact ProducerPortFamilies.shell_pair ProducerShellExamples.open_tickets.1 ProducerShellExamples.open_tickets.2
  exact shell.trans (ProducerPortReference.open_reports pre id)

theorem repeat_reports (pre : Steps (RefStep o) len RepeatedTrace.initial r)
    (id : CompleteRepeatedCalls.Named r p n c) :
    reader reports RepeatedSource.source r p n xs w ↔
      SocketRowHistory.reports SocketRowHistory.At RepeatedSource.source RepeatedTrace.initial.net
        (BinaryCopyExamples.repKey c) xs w := by
  have dec := ProducerShellExamples.repeat_tickets c
  have shell : reader reports RepeatedSource.source r p n xs w ↔ reader ProducerShellRows.reports RepeatedSource.source r p n xs w := by
    rw [at_name id (RefState.initialNet_of_steps pre),at_name id (RefState.initialNet_of_steps pre)]
    exact ProducerPortFamilies.shell_pair dec.1 dec.2
  exact shell.trans (ProducerPortReference.repeated_reports pre id)

theorem staggered (pre : Steps (RefStep o) len PortOrigin.Trace.openStart r)
    (id : key openSource r p n = some firstName) :
    (∃ w, reader reports openSource r p n OpenLocalHistory.staggered w ∧ select w = some false) ∧
    ∀ n : Fin (OpenLocalHistory.staggered.length + 1),
      ((FiniteSourceHistory.run (FiniteSourceHistory.initial openSource) (OpenLocalHistory.staggered.take n.val)).map fun s =>
        (LambdaSocketRows.locate openSource s BinaryCopyExamples.openTickets false).isSome &&
        (LambdaSocketRows.locate openSource s BinaryCopyExamples.openTickets true).isSome) = some false := by
  obtain ⟨⟨w,seen⟩,apart⟩ := SocketRowExposures.staggered
  exact ⟨⟨w,(open_reports pre id).mpr seen,BinaryCopyExamples.open_select seen⟩,apart⟩

theorem open_choice (pre : Steps (RefStep o) len PortOrigin.Trace.openStart r)
    (id : key openSource r p n = some firstName) : Justifies (reader reports) openSource r p n b ↔ b = false := by
  constructor
  · rintro ⟨_,_,read,sel⟩
    exact Option.some.inj (sel.symm.trans (BinaryCopyExamples.open_select ((open_reports pre id).mp read)))
  · rintro rfl; exact ⟨_,(staggered pre id).1⟩

/-- Any first live fan on this particular input recovers both tickets from
    its actual complete producers, including when the allocation changes. -/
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
  obtain ⟨pos,neg⟩ := ProducerShellPorts.tickets_at names BinaryCopyExamples.open_native
  exact (at_name id base).trans ((ProducerPortFamilies.shell_pair pos neg).trans
    (ProducerShellRows.at_key OpenPlacementResult.closed names BinaryCopyExamples.open_native ProducerShellHistories.open_rows))

theorem open_first (pre : Steps (RefStep o) len PortOrigin.Trace.openStart r)
    (first : PortOrigin.Trace.NoEarlierFan r) (live : HistoryOracle.LiveFan r p n) :
    Justifies (reader reports) openSource r p n b ↔ b = false := by
  constructor
  · rintro ⟨_,_,read,sel⟩
    exact Option.some.inj (sel.symm.trans (BinaryCopyExamples.open_select ((open_first_reports pre first live).mp read)))
  · rintro rfl
    obtain ⟨w,seen⟩ := SocketRowExposures.staggered.1
    exact ⟨_,w,(open_first_reports pre first live).mpr seen,BinaryCopyExamples.open_select seen⟩

theorem repeat_choice (pre : Steps (RefStep o) len RepeatedTrace.initial r)
    (id : CompleteRepeatedCalls.Named r p n c) : Justifies (reader reports) RepeatedSource.source r p n b ↔ b = true := by
  constructor
  · rintro ⟨_,_,read,sel⟩
    exact Option.some.inj (sel.symm.trans (BinaryCopyExamples.repeated_select c ((repeat_reports pre id).mp read)))
  · rintro rfl
    obtain ⟨w,seen⟩ := SocketRowExposures.repeated_reports true c
    exact ⟨_,w,(repeat_reports pre id).mpr seen,BinaryCopyExamples.repeated_select c seen⟩

private theorem fork_rows : reports omega g firstKey xs w ↔
    CompletePortLamping.graphReports ProducerForkPorts.map omega g firstKey xs w :=
  ProducerPortFamilies.fork_pair ProducerShellFrontier.first_arms.1 ProducerShellFrontier.first_arms.2
    ProducerForkPorts.first_request

private theorem operand_rows (arg : Bool) : reports omega g (operandKey arg) xs w ↔
    CompletePortLamping.graphReports ProducerOperandPorts.map omega g (operandKey arg) xs w := by
  have arms := ProducerShellFrontier.operand_arms arg
  apply ProducerPortFamilies.operand_pair arms.1 arms.2
  cases arg <;> decide +kernel

private theorem operand_names (arg : Bool) :
    ProducerOperandPorts.Names allLAPP (operandKey arg) 0 arg arg := by
  unfold ProducerOperandPorts.Names
  cases arg <;> decide +kernel

/-- Every successful source script at this complete crossing name contains
    just the first root beta. Each of its four marked wires is then present. -/
theorem first_script (orig : r.initialNet = g) (id : key omega r p n = some firstKey) :
    (∃ w, reader reports omega r p n xs w ∧ select w = some b) ↔ xs = [[]] ∧ b = false := by
  simp only [at_name id orig,fork_rows]
  exact ProducerForkPorts.first_on_script xs b

theorem first_table (orig : r.initialNet = g) (id : key omega r p n = some firstKey) :
    reader reports omega r p n [[]] (OmegaGenerationReport.crossingRows 0) :=
  (at_name id orig).mpr (fork_rows.mpr ProducerForkPorts.first_rows)

theorem crossing_script (orig : r.initialNet = g) (id : key omega r p n = some firstKey) :
    (reader reports omega r p n xs w ∧ select w = some b) ↔
      xs = [[]] ∧ w = OmegaGenerationReport.crossingRows 0 ∧ b = false := by
  constructor
  · rintro ⟨seen,pick⟩
    obtain ⟨rfl,rfl⟩ := (first_script orig id).mp ⟨w,seen,pick⟩
    obtain ⟨s,ran,rfl⟩ := fork_rows.mp ((at_name id orig).mp seen)
    obtain ⟨u,other,rows⟩ := ProducerForkPorts.first_rows
    cases Option.some.inj (ran.symm.trans other)
    exact ⟨rfl,rows,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨first_table orig id,rfl⟩

/-- The live operands after this crossing have different producer trees.
    Either tree identifies its own marked diagonal at any native prefix. -/
theorem operand_script (orig : r.initialNet = g) (id : key omega r p n = some (operandKey arg)) :
    (reader reports omega r p n xs w ∧ select w = some b) ↔
      xs = [[]] ∧ w = OmegaGenerationReport.frozenRows 0 arg arg ∧ b = true := by
  rw [at_name id orig,operand_rows]
  have known := operand_names arg
  constructor
  · rintro ⟨read,sel⟩
    obtain ⟨path,rows,bit,_⟩ := ProducerOperandPorts.selected_report known read sel
    exact ⟨path,rows,bit⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨ProducerOperandPorts.frozen_rows known,by cases arg <;> rfl⟩

theorem first_choice (orig : r.initialNet = g) (id : key omega r p n = some firstKey) :
    Justifies (reader reports) omega r p n b ↔ b = false := by
  constructor
  · rintro ⟨_,hit⟩; exact ((first_script orig id).mp hit).2
  · rintro rfl; exact ⟨[[]],(first_script orig id).mpr ⟨rfl,rfl⟩⟩

theorem operand_choice (orig : r.initialNet = g) (id : key omega r p n = some (operandKey arg)) :
    Justifies (reader reports) omega r p n b ↔ b = true := by
  constructor
  · rintro ⟨_,_,hit⟩; exact ((operand_script orig id).mp hit).2.2
  · rintro rfl; exact ⟨[[]],_,(operand_script orig id).mpr ⟨rfl,rfl,rfl⟩⟩

abbrev frames := (conservative 10).past.reverse
abbrev physical := OmegaPrefixReplay.conservative_trace 10

def three : List (Key × Bool) := [(firstKey,false),(operandKey true,true),(operandKey false,true)]

private def nameOf (c : SourceHistoryJoin.Contact) : Option (Key × Bool) := do
  return (← key omega c.state c.positive c.negative,c.answer)

set_option maxRecDepth 100000 in
theorem fired_names : (TraceSourceJoin.contacts [] frames).map nameOf = three.map some := by decide +kernel

private theorem on_list {nm : Key} {d : Bool} (initial : r.initialNet = g) (id : key omega r p n = some nm)
    (seen : (nm,d) ∈ three) : ∀ b, Justifies (reader reports) omega r p n b ↔ b = d := by
  simp only [three,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at seen
  rcases seen with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact fun _ => first_choice initial id
  · exact fun _ => operand_choice initial id
  · exact fun _ => operand_choice initial id

/-- Every one of the ten physical interactions is permitted by the same
    source relation. The three fan decisions follow from their port tables. -/
theorem ten_steps : Trace (Fires (reader reports) omega) frames seed (conservative 10) := by
  apply SourceTableSemantics.realize physical
  intro c mem
  change c ∈ TraceSourceJoin.contacts [] frames at mem
  have recorded := List.mem_map_of_mem (f := nameOf) mem
  rw [fired_names] at recorded
  obtain ⟨⟨nm,d⟩,seen,eq⟩ := List.mem_map.mp recorded
  obtain ⟨actual,id,same⟩ := Option.bind_eq_some_iff.mp eq.symm
  cases Option.some.inj same
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached (seed := seed) .nil physical c mem
  exact (on_list (RefState.initialNet_of_steps pre) id seen _).mpr rfl

private def eventName (e : ProducerEventDiamond.Event (TotalProducerPolicy.Record CompiledSiteNames.Name) Empty) :
    Option (Key × Bool) := do
  let .core .dupPos (some pos) := e.pos | none
  let .core .dupNeg (some neg) := e.neg | none
  let a ← e.charge.commit
  return ((pos,neg),← a.pairing)

set_option maxRecDepth 100000 in
private theorem ledger_names : (CompleteKeyHorizons.ledger allLAPP omega frames).filterMap eventName = three := by
  decide +kernel

theorem checked : CompleteKeyTraceCoverage.Checked reports allLAPP omega frames := by
  intro nm d mem b
  have h : (nm,d) ∈ three := by
    rw [← ledger_names]
    exact List.mem_filterMap.mpr ⟨_,mem,rfl⟩
  have atKey (u : RefState) (p n : Nat) (eq : u.initialNet = g) (id : key omega u p n = some nm) :
      CompleteKeyDecisions.Selects reports omega g nm b ↔ d = b := by
    rw [← eq,← CompleteKeyDecisions.at_key id,eq_comm (a := d) (b := b)]
    exact on_list eq id h b
  simp only [three,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact atKey _ _ _ rfl ProducerShellFrontier.first_name
  · exact atKey _ _ _ rfl ProducerShellFrontier.operand_names.1
  · exact atKey _ _ _ rfl ProducerShellFrontier.operand_names.2

theorem fixed_ten_steps : Trace (RefFire (CompleteKeyDecisions.fixed reports allLAPP omega)) frames seed (conservative 10) :=
  SourceTraceDecisions.replay (by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]) physical checked

abbrev fourthState := conservative 11
def fourthKey := (key omega fourthState 26 23).get (by decide +kernel)

theorem fourth_name : key omega fourthState 26 23 = some fourthKey := (Option.some_get _).symm

/-- The eleventh interaction copies a lambda. Its binder front now meets
    the fan produced at output slot one of the earlier COMM. -/
theorem fourth_reached : Trace (Fires (reader reports) omega) fourthState.past.reverse seed fourthState := by
  let o := FrontCopyFanHistory.compareRequests
  let move : PortOrigin.Trace.Move := ⟨13,22,.lam,.dupNeg⟩
  let f := frameOf o (conservative 10) 13 22 .lam .dupNeg
  have raw := NativeCoverageTree.next_fire (o := o) (m := move) (r := conservative 10) (by decide +kernel)
  have finish : NativeCoverageTree.next o (conservative 10) move = fourthState := by rfl
  have edge : Fires (reader reports) omega (conservative 10) f fourthState :=
    SourceTableSemantics.of_justified (finish ▸ raw) (fun _ absent => nomatch absent)
  have stream : frames ++ [f] = fourthState.past.reverse := by
    rw [← finish]
    change (conservative 10).past.reverse ++ [f] = (f :: (conservative 10).past).reverse
    exact (List.reverse_cons ..).symm
  exact stream ▸ ten_steps.append (.cons edge .nil)

theorem fourth_geometry :
    fourthKey.2 = .output (actionOf .dupPos .dupNeg false) 1 firstKey.1 firstKey.2 ∧
    OmegaDynamicCoverage.locate fourthState 26 23 = some 1 ∧
    (ProducerShellPorts.fromTree omega g true fourthKey.1).isSome = true ∧
    ProducerShellPorts.fromTree omega g false fourthKey.2 = none ∧
    ProducerForkPorts.request omega g fourthKey.2 = none ∧
    ProducerOperandPorts.recognized omega g false fourthKey.2 = false := by decide +kernel

/-- The positive producer supplies tickets, but at the independently
    identified two-beta source checkpoint neither finds a surviving shell. -/
theorem fourth_positive (i : Bool) :
    (ProducerPortFamilies.map omega g true fourthKey.1 [[],[]] (OmegaLampingProducerPorts.state 2) i).isNone = true := by
  cases i <;> decide +kernel

theorem fourth_missing (d : Bool) : ¬ Justifies (reader reports) omega fourthState 26 23 d := by
  obtain ⟨_,_,_,neg,fork,operand⟩ := fourth_geometry
  rintro ⟨xs,w,seen,pick⟩
  have atKey := (at_name fourth_name (show fourthState.initialNet = g from rfl)).mp seen
  have hole := ProducerPortFamilies.missing_negative neg fork operand atKey false false
  have present := ((BindingChoice.select_eq_some_iff ..).mp pick).1 false false
  simp [hole] at present

/-- On the very same reachable contact the independent finite family
    reader witnesses all four source bindings and permits exactly COMM. -/
theorem fourth_source (b : Bool) :
    Justifies LampingResidualCutReader.combined omega fourthState 26 23 b ↔ b = false :=
  OmegaGenerationReport.crossing_choice (OmegaPrefixReplay.conservative_trace 11).steps fourth_geometry.2.1

private def fourthSite : SourceDecisionView.Site (reader reports) ReachableSourceReference.closedInputs :=
  ⟨allLAPP,omega,by simp [ReachableSourceReference.closedInputs,omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped],
    _,fourthState,26,23,fourth_reached,(OmegaDynamicCoverage.locate_iff.mp fourth_geometry.2.1).2.1⟩

theorem not_covered : ¬ SourceDecisionView.Covered (reader reports) ReachableSourceReference.closedInputs := by
  intro coverage
  obtain ⟨b,choice⟩ := coverage fourthSite
  exact fourth_missing b choice

theorem no_contract (obs : ReferenceObservation) : ¬ CompleteKeySpecification.Contract reports obs := by
  intro spec
  obtain ⟨b,unique⟩ := spec.choices fourthSite
  exact fourth_missing b ((unique b).mpr rfl)

end S8S10.PortOrigin.ProducerPortFamilyExamples
