import S8S10.ProducerGroupedFanGap
import S8S10.GroupedProducerReports

namespace S8S10.PortOrigin.ProducerGroupedFanRepair

open ProducerGroupedFanGap (source seed g closed name state)
open CompleteKeyReference (reader)
open SourceTableSemantics (Justifies Fires)
open FrontCopyFanHistory (compareRequests)
open Schedule (Trace Steps)
open GroupedProducerReports (reports)
open CompleteMeetingKeys (key)
open CopyScopeHistory (developed)
open BindingChoice (select)

set_option maxRecDepth 100000

def groups := (GroupedProducerReports.pins source g name).get (by decide +kernel)

theorem root_window : developed groups source [[]] groups.cells :=
  SourceSocketPins.witnessed (pre := []) (cut := []) (by decide +kernel)

theorem first_report (initial : r.initialNet = g) (named : key source r p n = some name) :
    (reader reports source r p n xs w ∧ select w = some b) ↔
      developed groups source xs w ∧ w = groups.cells ∧ b = false := by
  have pins : GroupedProducerReports.pins source g name = some groups := (Option.some_get _).symm
  have on : GroupedProducerReports.eligible source g name = true := by decide +kernel
  have choice : select groups.cells = some false := by decide +kernel
  simp only [reader,named,Option.some.injEq,exists_eq_left',initial]
  constructor
  · rintro ⟨old | ⟨q,found,seen⟩,picked⟩
    · have filled := ((BindingChoice.select_eq_some_iff _ _).mp picked).1 false false
      simp [GroupedProducerReports.old_missing closed on old false false] at filled
    · cases Option.some.inj (found.symm.trans pins)
      have rows := CopyScopeHistory.value seen
      exact ⟨seen,rows,Option.some.inj (picked.symm.trans (rows ▸ choice))⟩
  · rintro ⟨seen,rfl,rfl⟩
    exact ⟨.inr ⟨_,pins,seen⟩,choice⟩

theorem first_choice (initial : r.initialNet = g) (named : key source r p n = some name) :
    Justifies (reader reports) source r p n b ↔ b = false := by
  constructor
  · rintro ⟨_,_,seen,pick⟩; exact ((first_report initial named).mp ⟨seen,pick⟩).2.2
  · rintro rfl
    exact ⟨_,_,(first_report initial named).mpr ⟨root_window,rfl,rfl⟩⟩

theorem first_cells (i j : Bool) : (groups.cells i j).map List.length = some (if i then 2 else 1) := by
  cases i <;> cases j <;> decide +kernel

def next := Nat.repeat (ReferenceDriver.tick compareRequests) 21 seed

theorem reached : Trace (Fires (reader reports) source) next.past.reverse seed next := by
  obtain ⟨_,steps⟩ := ReferenceDriver.repeat_prefix compareRequests 21 seed
  obtain ⟨fs,path,_⟩ := steps.labels
  have hist : next.past = fs.reverse ++ [] := FixedReference.past_of_trace path
  have raw : Trace (RefFire compareRequests) next.past.reverse seed next := by simpa [hist] using path
  apply SourceTableSemantics.realize raw
  let ok := fun (c : SourceHistoryJoin.Contact) => (key source c.state c.positive c.negative == some name) && !c.answer
  have only_ : (TraceSourceJoin.contacts [] next.past.reverse).all ok = true := by decide +kernel
  intro c mem
  obtain ⟨here,comm⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp only_ c mem)
  obtain ⟨_,path⟩ := TraceSourceJoin.reached (seed := seed) .nil raw c mem
  exact (first_choice (RefState.initialNet_of_steps path) (beq_iff_eq.mp here)).mpr (by simpa using comm)

def residual : CompleteMeetingKeys.Key :=
  let obj := TotalProducerHistory.Tree.input (CompiledSiteNames.Name.site [.arg] .syntax)
  let req := TotalProducerHistory.Tree.input (CompiledSiteNames.Name.site [.fn] (.fork []))
  (.output (actionOf .dupPos .dupNeg false) 3 name.1 name.2,
   .output (actionOf .lapp .dupNeg false) 2 (.input (.site [.arg,.body] .syntax))
     (.output (actionOf .lam .dupNeg false) 3 obj req))

theorem next_name : key source next 65 50 = some residual := by decide +kernel

theorem next_live : HistoryOracle.LiveFan next 65 50 := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  decide +kernel

theorem next_geometry :
    ProducerOperandPorts.recognized source g true residual.1 = true ∧
    ProducerOperandPorts.recognized source g false residual.2 = true ∧
    ((ProducerOperandPorts.oldTree source g residual.1).bind (ProducerOperandPorts.caller g true)) = none ∧
    GroupedProducerReports.pins source g residual = none := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,Option.isNone_iff_eq_none.mp (by decide +kernel)⟩

private theorem no_arm (xs s i) : ProducerPortFamilies.map source g true residual.1 xs s i = none := by
  let tree := (ProducerOperandPorts.oldTree source g residual.1).get (by decide +kernel)
  have missing : ProducerOperandPorts.caller g true tree = none := by decide +kernel
  change ProducerOperandPorts.fromNative source g true tree xs s i = none
  simp only [ProducerOperandPorts.fromNative,ProducerOperandPorts.checkpoint,missing]
  cases xs.getLast? <;> cases FiniteSourceHistory.run (FiniteSourceHistory.initial source) xs.dropLast <;> rfl

theorem successor_missing (initial : r.initialNet = g) (named : key source r p n = some residual) (b : Bool) :
    ¬ Justifies (reader reports) source r p n b := by
  rintro ⟨xs,w,⟨nm,at_,rd⟩,picked⟩
  cases Option.some.inj (at_.symm.trans named)
  rw [initial] at rd
  rcases rd with evt | ⟨pins,unknown,_⟩
  · have old := (ProducerEventFamilies.old_pair (ProducerEventFamilies.old_operand next_geometry.2.1)).mp evt
    obtain ⟨_,_,s,_,_,row⟩ := ProducerPortFamilies.row_origin closed old false
    have ready := ((BindingChoice.select_eq_some_iff _ _).mp picked).1 false false
    simp [row false,CompletePortLamping.table,CompletePortLamping.ports,no_arm] at ready
  · simp [next_geometry.2.2.2] at unknown

private def site : SourceDecisionView.Site (reader reports) ReachableSourceReference.closedInputs :=
  ⟨allLAPP,source,closed,_,next,65,50,reached,next_live⟩

theorem not_covered : ¬ SourceDecisionView.Covered (reader reports) ReachableSourceReference.closedInputs := by
  intro covers
  obtain ⟨b,use⟩ := covers site
  exact successor_missing (by decide +kernel) next_name b use

theorem no_contract (obs : ReferenceObservation) : ¬ CompleteKeySpecification.Contract reports obs := by
  intro spec
  obtain ⟨b,only⟩ := spec.choices site
  exact successor_missing (by decide +kernel) next_name b ((only b).mpr rfl)

/-- The independent decoder also follows the sockets of copies of earlier
    objects. Use that one fixed source relation for the entire execution. -/
abbrev windows := InputGraphCopyWindows.source FrozenSocketOrigins.pins
abbrev independent := CompleteKeyReference.lift windows
def halt := (ReferenceDriver.finish? compareRequests 65 seed).get (by decide +kernel)

private def tested (c : SourceHistoryJoin.Contact) := (ProducerBindingTransport.key c.state c.positive c.negative).any fun k =>
  (FrozenSocketOrigins.pins source g k).any fun pins =>
    SourceSocketPins.check source pins [] [] && select pins.cells == some c.answer

theorem six_windows : (TraceSourceJoin.contacts [] halt.past.reverse).all tested = true := by decide +kernel

theorem six_decisions :
    (TraceSourceJoin.contacts [] halt.past.reverse).map SourceHistoryJoin.Contact.answer =
      [false,true,true,false,true,true] := by decide +kernel

private theorem finished : ReferenceDriver.finish? compareRequests 65 seed = some halt := (Option.some_get _).symm

theorem independent_halt : CompleteKeySpecification.Halt independent allLAPP source halt.past.reverse halt := by
  have full := LocalTerminalDriver.frames finished
  refine ⟨(CompleteKeyReference.traces windows closed).mpr (SourceTableSemantics.realize full ?_),
    (ref_terminal_iff _ _).mp (ReferenceDriver.sound finished).2⟩
  intro c mem
  obtain ⟨k,here,check⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp six_windows c mem)
  obtain ⟨pins,decoded,rows⟩ := (Option.any_eq_true ..).mp check
  obtain ⟨cut,pick⟩ := Bool.and_eq_true_iff.mp rows
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached (seed := seed) .nil full c mem
  have init_ := RefState.initialNet_of_steps pre
  exact ⟨[[]],pins.cells,⟨k,here,pins,init_ ▸ decoded,SourceSocketPins.witnessed (pre := []) (cut := []) cut⟩,
    beq_iff_eq.mp pick⟩

private theorem consistent : SourceReportSchedules.Consistent windows := by
  rintro _ _ _ _ _ ⟨_,_,⟨p,at_,seen⟩,pick⟩ ⟨_,_,⟨q,here,other⟩,choose⟩
  cases Option.some.inj (at_.symm.trans here)
  cases CopyScopeHistory.developed_unique seen other
  exact Option.some.inj (pick.symm.trans choose)

/-- With the independent grouped-window interpretation, every maximal
    schedule has the same charged length and final native graph. -/
theorem independent_schedules
    (sched : Schedule.MaximalRun (Schedule.Unlabelled (Fires (reader independent) source)) seed out) :
    ∃ u, out = some (halt.past.reverse.length,u) ∧
      CompleteKeySpecification.decorated allLAPP source u = CompleteKeySpecification.decorated allLAPP source halt ∧
      graphOf u.net = graphOf halt.net := by
  have checked := SourceTraceDecisions.checks_of_consistent (SourceTraceDecisions.lift_consistent consistent) independent_halt.1
  have fixed := SourceTraceDecisions.replay closed (LocalTerminalDriver.frames finished) checked
  exact CompleteKeyTraceCoverage.schedules (pick := CompleteKeyDecisions.choose independent source g)
    closed fixed independent_halt.2 checked sched

abbrev contacts := TraceSourceJoin.contacts [] halt.past.reverse
theorem six : contacts.length = 6 := by
  simpa only [List.length_map] using congrArg List.length six_decisions
def donor (i : Fin 6) := contacts.get (i.cast six.symm)

private theorem member (i : Fin 6) : donor i ∈ contacts := List.get_mem _ _

private def nativeName (c : SourceHistoryJoin.Contact) := key source c.state c.positive c.negative
private theorem all_named (i : Fin 6) : (nativeName (donor i)).isSome = true := by
  have full := LocalTerminalDriver.frames finished
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached (seed := seed) .nil full _ (member i)
  exact Option.isSome_iff_exists.mpr (CompleteMeetingKeys.total closed pre
    (TraceContactCommit.realized full _ (member i)).1)

def fullName (i : Fin 6) : CompleteMeetingKeys.Key := (nativeName (donor i)).get (all_named i)
theorem donor_name (i : Fin 6) :
    key source (donor i).state (donor i).positive (donor i).negative = some (fullName i) :=
  (Option.some_get _).symm

private def decoded (nm : CompleteMeetingKeys.Key) :=
  (CompleteMeetingKeys.oldKey (SourcePlacementRecovery.fromGraph g) source g nm).bind
    (FrozenSocketOrigins.pins source g)

private theorem decoded_window (i : Fin 6) : ∃ p, decoded (fullName i) = some p ∧
    SourceSocketPins.check source p [] [] = true ∧ select p.cells = some (donor i).answer := by
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached (seed := seed) .nil (LocalTerminalDriver.frames finished) _ (member i)
  have legacy := CompleteMeetingKeys.old_key_eq (donor_name i)
  simp only [SourcePlacementRecovery.placement,RefState.initialNet_of_steps pre] at legacy
  obtain ⟨k,atKey,checked⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp six_windows _ (member i))
  obtain ⟨p,pins,rows⟩ := (Option.any_eq_true ..).mp checked
  obtain ⟨win,choice⟩ := Bool.and_eq_true_iff.mp rows
  exact ⟨p,by rw [decoded,← legacy,atKey]; exact pins,win,beq_iff_eq.mp choice⟩

private theorem all_decoded (i : Fin 6) : (decoded (fullName i)).isSome = true := by
  obtain ⟨p,found,_⟩ := decoded_window i
  exact Option.isSome_iff_exists.mpr ⟨p,found⟩

def sourcePins (i : Fin 6) := (decoded (fullName i)).get (all_decoded i)

theorem source_window (i : Fin 6) : SourceSocketPins.check source (sourcePins i) [] [] = true ∧
    select (sourcePins i).cells = some (donor i).answer := by
  obtain ⟨p,found,checked⟩ := decoded_window i
  have canonical : decoded (fullName i) = some (sourcePins i) := (Option.some_get _).symm
  exact Option.some.inj (found.symm.trans canonical) ▸ checked

theorem independent_tables (i : Fin 6) :
    independent source g (fullName i) [[]] (sourcePins i).cells ∧
    select (sourcePins i).cells = some (donor i).answer := by
  have named : decoded (fullName i) = some (sourcePins i) := (Option.some_get _).symm
  obtain ⟨native,loc,found⟩ := Option.bind_eq_some_iff.mp named
  exact ⟨⟨native,loc,_,found,SourceSocketPins.witnessed (pre := []) (cut := []) (source_window i).1⟩,
    (source_window i).2⟩

private theorem possible_scripts (leg : FiniteSourceHistory.run (FiniteSourceHistory.initial source) xs = some s) :
    xs = [] ∨ xs = [[]] := by
  have lim : xs.length ≤ 1 := SourceExhaustion.length_of_check (accept := fun _ => true) (by decide +kernel) leg
  cases xs with
  | nil => exact .inl rfl
  | cons p ps =>
    obtain ⟨u,at_,_⟩ := Option.bind_eq_some_iff.mp leg
    have enabled := FiniteSourceHistory.mem_redexAddresses.mpr ⟨u,at_⟩
    have one : FiniteSourceHistory.redexAddresses (FiniteSourceHistory.initial source) = [[]] := by decide +kernel
    simp only [one,List.mem_singleton] at enabled
    have tail : ps = [] := List.length_eq_zero_iff.mp (by
      change ps.length + 1 ≤ 1 at lim
      omega)
    simp [enabled,tail]

private def absent (nm : CompleteMeetingKeys.Key) (xs : List Source.Addr) := (FiniteSourceHistory.run
    (FiniteSourceHistory.initial source) xs).any fun s =>
  (ProducerPortFamilies.map source g true nm.1 xs s false).isNone

private def gap (nm : CompleteMeetingKeys.Key) :=
  (GroupedProducerReports.pins source g nm).isNone && !ProducerEventFamilies.enabled source g nm &&
    absent nm [] && absent nm [[]]

private theorem later_checks (i : Fin 6) (later : i ≠ 0) : gap (fullName i) = true := by
  have checked : contacts.tail.all (fun c => (nativeName c).any gap) = true := by decide +kernel
  have mem : donor i ∈ contacts.tail := by
    revert later
    refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) i
    have bound : j.val < contacts.tail.length := by rw [List.length_tail,six]; exact j.isLt
    have entry := List.getElem_mem (l := contacts.tail) bound
    rw [List.getElem_tail] at entry
    exact entry
  simpa only [nativeName,donor_name,Option.any_some] using List.all_eq_true.mp checked _ mem

theorem later_gap (i : Fin 6) (later : i ≠ 0) :
    GroupedProducerReports.pins source g (fullName i) = none ∧ ProducerEventFamilies.enabled source g (fullName i) = false ∧
      ∀ {xs s}, FiniteSourceHistory.run (FiniteSourceHistory.initial source) xs = some s →
        ProducerPortFamilies.map source g true (fullName i).1 xs s false = none := by
  have facts := later_checks i later
  simp only [gap,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true'] at facts
  obtain ⟨⟨⟨pins,off⟩,empty⟩,root⟩ := facts
  refine ⟨pins,off,fun ran => ?_⟩
  rcases possible_scripts ran with rfl | rfl
  · simpa only [absent,ran,Option.any_some,Option.isNone_iff_eq_none] using empty
  · simpa only [absent,ran,Option.any_some,Option.isNone_iff_eq_none] using root

attribute [local irreducible] fullName

/-- Keys two through six lack even the first table cell in every old
    report, whether or not their contact is reached under that reader. -/
theorem later_missing (i : Fin 6) (later : i ≠ 0) (seen : reports source g (fullName i) xs w) :
    w false false = none := by
  obtain ⟨pins,off,noArm⟩ := later_gap i later
  generalize fullName i = nm at pins off noArm seen
  rcases seen with old | ⟨_,found,_⟩
  · obtain ⟨pre,_,s,_,ran,row⟩ := ProducerPortFamilies.row_origin closed ((ProducerEventFamilies.old_pair off).mp old) false
    simp [row false,CompletePortLamping.table,CompletePortLamping.ports,noArm ran]
  · simp [pins] at found

theorem first_name : fullName 0 = name := by decide +kernel

theorem same_first_pins : (sourcePins 0).cells = groups.cells := by
  have found : decoded (fullName 0) = some (sourcePins 0) := (Option.some_get _).symm
  rw [first_name] at found
  have initial : decoded name = some groups := rfl
  exact congrArg CopyScopeHistory.Pins.cells (Option.some.inj (found.symm.trans initial))

/-- Exactly one of the six complete keys admits four simultaneously
    present cells under the first repair. All six independent grouped
    reports remain available to a reader which interprets copied sockets. -/
theorem complete_iff (i : Fin 6) :
    (∃ xs w, reports source g (fullName i) xs w ∧ ∀ a b, (w a b).isSome = true) ↔ i = 0 := by
  constructor
  · rintro ⟨_,_,rd,full⟩
    by_cases first : i = 0
    · exact first
    have at_ := full false false
    simp [later_missing i first rd] at at_
  · rintro rfl
    rw [first_name]
    refine ⟨[[]],groups.cells,.inr ⟨groups,(Option.some_get _).symm,root_window⟩,?_⟩
    intro a b; rfl

end S8S10.PortOrigin.ProducerGroupedFanRepair
