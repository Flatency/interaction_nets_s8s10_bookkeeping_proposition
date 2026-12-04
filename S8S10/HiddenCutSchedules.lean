import S8S10.HiddenCutRepair

namespace S8S10.PortOrigin.HiddenCutSchedules

open HiddenCutGap (source eager seed closed producer)
open SourceReportSchedules (Reports Selects reader)
open ProducerBindingTransport (Key key)
open SourceTableSemantics (Fires)
open Schedule (Trace Unlabelled MaximalRun)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

abbrev g := compileRoot eager source
private def witness : Oracle := fun _ _ _ => true
def stop : RefState := Nat.repeat (ReferenceDriver.tick witness) 16 seed
abbrev frames := stop.past.reverse
abbrev contacts := TraceSourceJoin.contacts [] frames

/-- The ordinary APP return is the first contact in the driver witness. -/
def returnKey : Key := (contacts[0]?.bind fun c => key c.state c.positive c.negative).get (by decide +kernel)

private def identify (c : SourceHistoryJoin.Contact) :=
  (c.positive,c.negative,c.answer,key c.state c.positive c.negative)

/-- These are all native fan meetings on the replayed schedule in order. -/
theorem meetings : contacts.map identify =
    [(24,17,true,some returnKey),(12,23,true,some producer)] := by decide +kernel

private def focus := (MultiOwnerBodyReturn.fromKey source g returnKey).get (by decide +kernel)

/-- After exposing the identity in function position, the old APP-return reader
    sees the copying event and agrees on the ordered row and column addresses. -/
theorem old_return (d : Bool) : Selects CopiedReturnReference.reports source g returnKey d ↔ d = true := by
  have found : MultiOwnerBodyReturn.fromKey source g returnKey = some focus := (Option.some_get _).symm
  have two : (IdentityCallerWindow.two focus (FiniteSourceHistory.initial source)).isSome = true := by decide +kernel
  have exposed : ReturnPortAgreement.Exposed source focus := Or.inr (Or.inl (Option.isSome_iff_exists.mp two))
  have same : ∀ b, AffineReturnPorts.sites focus.row b = AffineReturnPorts.sites focus.col b := by decide +kernel
  rw [CopiedReturnDecisions.at_return closed (Readback.graphInput_compile eager closed) found]
  exact and_iff_left (Or.inl ⟨exposed,same⟩)

theorem raw : ∃ o, Trace (RefFire o) frames seed stop := by
  obtain ⟨_,steps⟩ := ReferenceDriver.repeat_prefix witness 16 seed
  obtain ⟨fs,path,_⟩ := steps.labels
  change Trace (RefFire witness) fs seed stop at path
  refine ⟨witness,?_⟩
  rw [show frames = fs by simp [frames,FixedReference.past_of_trace path,seed,refInit]]
  exact path

theorem endpoint : frames.length = 16 ∧ NoActivePair nativeSignature stop.net ∧
    Readback.graphRoot? (graphOf stop.net) = some HiddenCutGap.result := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  apply (ref_terminal_iff witness stop).mp
  apply ReferenceDriver.next_none.mp
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

/-- A reader admitting exactly ANN at the two audited keys replays this terminal
    development. Scheduling freedom away from the witness is preserved. -/
theorem decisions_of {D : Reports} (first : ∀ d, Selects D source g returnKey d ↔ d = true)
    (second : ∀ d, Selects D source g producer d ↔ d = true) :
    TerminalReportTables.Decisions D eager source frames stop := by
  refine ⟨raw,endpoint.2.1,?_⟩
  intro c mem
  have has : identify c ∈ contacts.map identify := List.mem_map_of_mem mem
  rw [meetings] at has
  rcases List.mem_cons.mp has with left | rest
  · have e : c.answer = true ∧ key c.state c.positive c.negative = some returnKey := by
      exact ⟨congrArg (fun v => v.2.2.1) left,congrArg (fun v => v.2.2.2) left⟩
    exact ⟨_,e.2,e.1 ▸ first⟩
  · have right := List.mem_singleton.mp rest
    have e : c.answer = true ∧ key c.state c.positive c.negative = some producer := by
      exact ⟨congrArg (fun v => v.2.2.1) right,congrArg (fun v => v.2.2.2) right⟩
    exact ⟨_,e.2,e.1 ▸ second⟩

theorem maximal_of {D : Reports} (cert : TerminalReportTables.Decisions D eager source frames stop)
    (tr : MaximalRun (Unlabelled (Fires (reader D) source)) seed out) :
    ∃ r, out = some (16,r) ∧ graphOf r.net = graphOf stop.net ∧
      Readback.graphRoot? (graphOf r.net) = some HiddenCutGap.result ∧
      ∀ v, ResidualRequestReadback.observation.denotes r v ↔ v = HiddenCutGap.result := by
  obtain ⟨r,fin,eq⟩ := cert.maximal closed tr
  have bare : Readback.graphRoot? (graphOf r.net) = some HiddenCutGap.result := eq ▸ endpoint.2.2
  refine ⟨r,endpoint.1 ▸ fin,eq,bare,?_⟩
  intro v
  change RetainedRoot.atRoot (graphOf r.net) _ v ↔ v = HiddenCutGap.result
  simp [RetainedRoot.atRoot,bare,eq_comm]

/-- Every enabled fan on every reader-legal prefix has one of the two
    producer keys, even when an interleaving changes the allocation numbers. -/
theorem enabled_of {D : Reports} (cert : TerminalReportTables.Decisions D eager source frames stop)
    (pre : Schedule.Steps (Unlabelled (Fires (reader D) source)) n seed r)
    (live : HistoryOracle.LiveFan r p q) :
    ∃ k, key r p q = some k ∧ (k = returnKey ∨ k = producer) ∧
      ∀ d, SourceTableSemantics.Justifies (reader D) source r p q d ↔ d = true := by
  have path := (SourceAllowedRuns.AgreesFrom.prefixes (cert.agrees closed)).mp pre
  obtain ⟨c,mem,k,hc,here⟩ := cert.enabled closed path live
  obtain ⟨newName,hname,law⟩ := cert.choices c mem
  cases Option.some.inj (hname.symm.trans hc)
  have member : identify c ∈ contacts.map identify := List.mem_map_of_mem mem
  rw [meetings] at member
  have match_ : (k = returnKey ∨ k = producer) ∧ c.answer = true := by
    rcases List.mem_cons.mp member with l | r
    · have got : key c.state c.positive c.negative = some returnKey := congrArg (fun v => v.2.2.2) l
      exact ⟨Or.inl (Option.some.inj (hc.symm.trans got)),congrArg (fun v => v.2.2.1) l⟩
    · have eq := List.mem_singleton.mp r
      have got : key c.state c.positive c.negative = some producer := congrArg (fun v => v.2.2.2) eq
      exact ⟨Or.inr (Option.some.inj (hc.symm.trans got)),congrArg (fun v => v.2.2.1) eq⟩
  refine ⟨_,here,match_.1,fun d => ?_⟩
  rw [SharedInputGraphSpec.named _ here,RefState.initialNet_of_steps path]
  exact (law d).trans (by rw [match_.2])

/-- The terminal witness uses sixteen native interactions, including two
    ANN patches and no COMM patch. -/
theorem charges : frames.length = 16 ∧ frames.filterMap (·.action.pairing) = [true,true] := by
  decide +kernel

/-- The original APP return remains an ANN in the extended report union. -/
theorem first_choice (d : Bool) : Selects ResidualCutReference.reports source g returnKey d ↔ d = true :=
  (ResidualCutReference.old_preserved closed (Readback.graphInput_compile eager closed)
    ⟨true,(old_return true).mpr rfl⟩).trans (old_return d)

abbrev fires := Fires (reader ResidualCutReference.reports) source

theorem decisions : TerminalReportTables.Decisions ResidualCutReference.reports eager source frames stop :=
  decisions_of first_choice (fun _ => HiddenCutRepair.new_choice)

/-- The displayed 16-step path is itself legal under the extended report reader. -/
theorem counted : Trace fires frames seed stop ∧ frames.length = 16 ∧
    frames.filterMap (·.action.pairing) = [true,true] :=
  ⟨decisions.paths.2,charges⟩

/-- Every maximal schedule halts after exactly sixteen interactions. Its entire
    net has the witness graph and the rooted reader denotes precisely λy. y F. -/
theorem maximal (tr : MaximalRun (Unlabelled fires) seed out) :
    ∃ r, out = some (16,r) ∧ graphOf r.net = graphOf stop.net ∧
      Readback.graphRoot? (graphOf r.net) = some HiddenCutGap.result ∧
      ∀ v, ResidualRequestReadback.observation.denotes r v ↔ v = HiddenCutGap.result :=
  maximal_of decisions tr

theorem enabled (pre : Schedule.Steps (Unlabelled fires) n seed r)
    (live : HistoryOracle.LiveFan r p q) :
    ∃ k, key r p q = some k ∧ (k = returnKey ∨ k = producer) ∧
      ∀ d, SourceTableSemantics.Justifies (reader ResidualCutReference.reports) source r p q d ↔ d = true :=
  enabled_of decisions pre live

end S8S10.PortOrigin.HiddenCutSchedules
