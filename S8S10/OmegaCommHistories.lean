import S8S10.CommHistorySearch
import S8S10.OmegaGridGenerations

namespace S8S10.PortOrigin.OmegaCommHistories

open Source (Addr)
open Development (Marked)
open CompleteMeetingKeys (Key)
open CompletePortLamping (Ports table ports transported lexical)
open CommRowSourceHistory (Reads full afterRow atColumn rowIndex columnIndex event)
open ProducerShellFrontier (firstKey)
open ProducerOmegaPeriod (completeName)
open OmegaAuditedOrigins (Shape Names g seed)
open OmegaGridGenerations (binding)
open OmegaLampingProducerPorts (state leaf)
open OmegaDynamicSource (arm)
open OmegaGenerationReport (steps crossingRows frozenRows)
open ReferenceExamples (omega)
open FiniteSourceHistory (run initial)

abbrev base := FrozenOperandPortBindings.map
abbrev reports := CommRowSourceHistory.reports base
abbrev reader := CompleteKeyReference.reader reports

private theorem closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

private theorem code (k : Nat) : ∃ nm, completeName (.crossing k) = some nm ∧ Names nm (.crossing k) :=
  OmegaGridGenerations.full_name (.crossing k)

private theorem old_positive (named : Names nm (.crossing k)) :
    CommRowSourceHistory.old omega g nm.1 = some (OmegaGridGenerations.crossPos k) :=
  (OmegaGridGenerations.named_legs named).1

private theorem current_event (named : Names nm (.crossing k)) (ran : run (initial omega) xs = some before) :
    event omega g nm.1 before = some (cut,s) ↔ xs = steps k ∧ cut = [] ∧ s = state (k+1) := by
  rw [event,old_positive named,Option.bind_some]
  exact OmegaLampingProducerPorts.event_iff (OmegaLampingProducerPorts.crossing_mover allLAPP k) ran

structure CrossWires (q : Ports) : Prop where
  pos : ∀ i side use, binding (q.positive i) side use = some (side == i)
  neg : ∀ j side use, binding (q.negative j) side use = some (use == j)

private theorem CrossWires.full (k : Nat) (w : CrossWires q) : full (state (k+1)) q = true := by
  rw [CommRowSourceHistory.full_select,OmegaGridGenerations.crossing_of_bindings k q w.pos w.neg]
  rfl

private theorem first_code : completeName (.crossing 0) = some firstKey := by decide +kernel

private theorem first_iff : Reads base omega g firstKey xs s q ↔ run (initial omega) xs = some s ∧
    q = ports base omega g firstKey xs s := CommRowSourceHistory.base_iff (by rfl) (by rfl)

private theorem first_wires : CrossWires (ports base omega g firstKey [[]] (state 1)) :=
  ⟨fun i side use => (OmegaGridGenerations.initial_bindings i side use).1,
    fun j side use => (OmegaGridGenerations.initial_bindings j side use).2⟩

/-- One datum for a generation contains the emitted arms themselves. Its
    uniqueness assertion constrains every possible birth on every finite
    script that can contribute the four necessary source bindings. -/
structure Births (k : Nat) (nm : Key) : Prop where
  witness : ∃ q, Reads base omega g nm (steps (k+1)) (state (k+1)) q ∧ CrossWires q
  exact : ∀ {xs s q}, Reads base omega g nm xs s q → full s q = true →
    xs = steps (k+1) ∧ s = state (k+1) ∧ CrossWires q

private theorem first : Births 0 firstKey := by
  refine ⟨⟨_,first_iff.mpr ⟨OmegaDynamicSource.source_history 1,rfl⟩,first_wires⟩,?_⟩
  intro xs s q h occupied
  obtain ⟨ran,rfl⟩ := first_iff.mp h
  let w := table s (lexical s) (ports base omega g firstKey xs s)
  have reported := FrozenOperandPortBindings.first_report.mp
    ((CompletePortLamping.reports_iff base closed).mpr ⟨s,ran,(rfl : _ = w)⟩)
  have at_ := ((ProducerForkPorts.first_on_script xs false).mp ⟨w,reported,(CommRowSourceHistory.full_select ..).mp occupied⟩).1
  subst xs
  obtain rfl := Option.some.inj (ran.symm.trans (OmegaDynamicSource.source_history 1))
  exact ⟨rfl,rfl,first_wires⟩

private theorem next_wires (k : Nat) (named : Names nm (.crossing (k+1))) (w : CrossWires q) :
    CrossWires (afterRow omega g nm.1 true q (state (k+1)) (state (k+1)) (state (k+2)) [[]]) := by
  constructor
  · intro i side use
    have pin := (OmegaLampingProducerPorts.crossing_ports allLAPP (k+1) i false).1
    change binding ((CommRowSourceHistory.old omega g nm.1).bind _) side use = _
    rw [old_positive named]
    simp only [Option.bind_some,OmegaGridGenerations.crossPos,pin,LampingProducerPorts.Port.admits,binding]
    cases side <;> cases i <;> rfl
  · intro j side use
    change binding (CommPortBindings.carry (state (k+1)) (steps (0+1))
      (CommPortBindings.joint (q.positive true) (q.negative j))) side use = _
    rw [OmegaGridGenerations.binding_carry,OmegaGridGenerations.binding_joint,w.pos,w.neg]
    rfl

private theorem next_reads {k : Nat} (oldId : completeName (.crossing k) = some prev)
    (current : completeName (.crossing (k+1)) = some nm) (named : Names nm (.crossing (k+1)))
    (old : Births k prev) : Reads base omega g nm xs s q ↔
      xs = steps (k+2) ∧ s = state (k+2) ∧ ∃ before,
        Reads base omega g prev (steps (k+1)) (state (k+1)) before ∧ CrossWires before ∧
        q = afterRow omega g nm.1 true before (state (k+1)) (state (k+1)) (state (k+2)) [[]] := by
  have shape := OmegaGridGenerations.successor_row oldId current
  have hnm : nm = (nm.1,CommPortBindings.row prev.1 prev.2 true) := Prod.ext rfl shape
  conv =>
    lhs
    rw [hnm,CommRowSourceHistory.row_iff]
  constructor
  · rintro ⟨ps,birth,before,ds,mid,cut,prior,four,more,found,script,contents⟩
    obtain ⟨rfl,rfl,wires⟩ := old.exact prior four
    have ran : run (initial omega) (steps (k+1) ++ ds) = some mid := by
      simp [FiniteSourceHistory.run_append,OmegaDynamicSource.source_history,more]
    obtain ⟨same,rfl,rfl⟩ := (current_event named ran).mp found
    have empty : ds = [] := by simpa using same
    subst ds
    obtain rfl := (Option.some.inj more).symm
    refine ⟨?_,rfl,before,prior,wires,contents⟩
    simpa only [List.append_nil,List.replicate_succ'] using script
  · rintro ⟨rfl,rfl,before,prior,wires,rfl⟩
    have ev := (current_event named (OmegaDynamicSource.source_history (k+1))).mpr ⟨rfl,rfl,rfl⟩
    exact ⟨steps (k+1),state (k+1),before,[],state (k+1),[],prior,wires.full k,rfl,ev,
      by simp only [List.append_nil,steps,List.replicate_succ'],rfl⟩

theorem crossing_births (k : Nat) (id : completeName (.crossing k) = some nm) : Births k nm := by
  induction k generalizing nm with
  | zero => cases Option.some.inj (id.symm.trans first_code); exact first
  | succ k ih =>
    obtain ⟨prev,oldId,_⟩ := code k
    obtain ⟨now,check,named⟩ := code (k+1)
    cases Option.some.inj (check.symm.trans id)
    have before := ih oldId
    obtain ⟨q,h,w⟩ := before.witness
    refine ⟨⟨_,(next_reads oldId id named before).mpr ⟨rfl,rfl,q,h,w,rfl⟩,next_wires k named w⟩,?_⟩
    intro xs s q h _
    obtain ⟨rfl,rfl,prev,_,w,rfl⟩ := (next_reads oldId id named before).mp h
    exact ⟨rfl,rfl,next_wires k named w⟩

private theorem force_cross (id : completeName (.crossing k) = some nm) (h : Reads base omega g nm xs s q)
    (picked : BindingChoice.select (table s (lexical s) q) = some d) :
    xs = steps (k+1) ∧ s = state (k+1) ∧ CrossWires q ∧ d = false := by
  cases k with
  | zero =>
    cases Option.some.inj (id.symm.trans first_code)
    obtain ⟨ran,rfl⟩ := first_iff.mp h
    have rpt := FrozenOperandPortBindings.first_report.mp
      ((CompletePortLamping.reports_iff base closed).mpr ⟨s,ran,rfl⟩)
    obtain ⟨rfl,rfl⟩ := (ProducerForkPorts.first_on_script xs d).mp ⟨_,rpt,picked⟩
    obtain rfl := Option.some.inj (ran.symm.trans (OmegaDynamicSource.source_history 1))
    exact ⟨rfl,rfl,first_wires,rfl⟩
  | succ k =>
    obtain ⟨old,oldId,_⟩ := code k
    obtain ⟨now,nowId,named⟩ := code (k+1)
    cases Option.some.inj (nowId.symm.trans id)
    obtain ⟨rfl,rfl,_,_,w,rfl⟩ := (next_reads oldId id named (crossing_births k oldId)).mp h
    have wires := next_wires k named w
    exact ⟨rfl,rfl,wires,Option.some.inj (picked.symm.trans ((CommRowSourceHistory.full_select ..).mp (wires.full _)))⟩

theorem crossing_selected (id : completeName (.crossing k) = some nm) :
    reports omega g nm xs w ∧ BindingChoice.select w = some d ↔
      xs = steps (k+1) ∧ w = crossingRows k ∧ d = false := by
  rw [show reports omega g nm xs w ↔ _ from CommRowSourceHistory.lexical_iff (P := base) closed]
  constructor
  · rintro ⟨⟨s,q,read,rfl⟩,picked⟩
    obtain ⟨rfl,rfl,wires,rfl⟩ := force_cross id read picked
    exact ⟨rfl,OmegaGridGenerations.crossing_of_bindings k q wires.pos wires.neg,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    obtain ⟨q,read,wires⟩ := (crossing_births k id).witness
    exact ⟨⟨_,q,read,OmegaGridGenerations.crossing_of_bindings k q wires.pos wires.neg⟩,rfl⟩

private theorem operand_table (id : completeName (.operand k arg) = some nm) (w : CrossWires q) (col : Bool) :
    let actual := atColumn base omega g nm.2 col q (steps (k+1)) (state (k+1))
    table (state (k+1)) (lexical (state (k+1))) actual = frozenRows k col arg := by
  apply OmegaGridGenerations.operand_of_bindings
  · intro i side use
    change binding (CommPortBindings.joint (q.positive i) (q.negative col)) side use = _
    rw [OmegaGridGenerations.binding_joint,w.pos,w.neg]
    rfl
  · intro j side use
    change binding (FrozenOperandPortBindings.map omega g false nm.2 (steps (k+1)) (state (k+1)) j) side use = _
    rw [OmegaGridGenerations.operand_fallback id j]
    cases j <;> cases side <;> cases use <;> cases arg <;> rfl

/-- A column and an operand socket are reconstructed independently. Equal
    coordinates give a diagonal table; mixed coordinates give four observed
    empty cells. The source script is forced in both cases. -/
theorem operands (left : completeName (.operand k col) = some m) (right : completeName (.operand k arg) = some n) :
    reports omega g (m.1,n.2) xs w ↔ xs = steps (k+1) ∧ w = frozenRows k col arg := by
  obtain ⟨parent,id,_⟩ := code k
  obtain ⟨_,_,_,_,neg⟩ := OmegaGridGenerations.operand_lapp right
  have noRow : rowIndex n.2 = none := by rw [neg]; cases arg <;> rfl
  have pos := OmegaGridGenerations.operand_column id left
  rw [show reports omega g (m.1,n.2) xs w ↔ _ from CommRowSourceHistory.lexical_iff (P := base) closed]
  constructor
  · rintro ⟨s,q,read,rfl⟩
    rw [pos,CommRowSourceHistory.column_iff noRow] at read
    obtain ⟨prev,prior,four,rfl⟩ := read
    obtain ⟨rfl,rfl,paths⟩ := (crossing_births k id).exact prior four
    exact ⟨rfl,operand_table right paths col⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨prev,prior,wires⟩ := (crossing_births k id).witness
    refine ⟨_,_,?_,operand_table right wires col⟩
    rw [pos,CommRowSourceHistory.column_iff noRow]
    exact ⟨prev,prior,wires.full k,rfl⟩

theorem selected (id : completeName shape = some nm) :
    reports omega g nm xs w ∧ BindingChoice.select w = some d ↔
      xs = shape.script ∧ w = shape.rows ∧ shape.choice = some d := by
  cases shape with
  | crossing k =>
    rw [crossing_selected id]
    change _ ↔ _ ∧ _ ∧ some false = some d
    simp [Shape.rows,Shape.script,eq_comm]
  | operand k b =>
    rw [show reports omega g nm xs w ↔ _ from operands id id]
    change (_ ∧ w = frozenRows k b b) ∧ _ ↔ _ ∧ w = frozenRows k b b ∧ _
    simp only [OmegaAuditedOrigins.Shape.choice,OmegaAuditedOrigins.Shape.rows,OmegaAuditedOrigins.Shape.script]
    grind

/-- All schedules exposing this pair use the same producer names and the
    same source report. The competing oracle is used only for identifying
    which actual sites are reachable; the entire report was derived above. -/
theorem waiting (pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) l seed r)
    (live : HistoryOracle.LiveFan r p n) (d : Bool) :
    SourceTableSemantics.Justifies reader omega r p n d ↔ d = FrontCopyFanHistory.compareRequests r p n := by
  obtain ⟨shape,raw⟩ := ProducerOmegaCofinal.classify pre live
  obtain ⟨nm,id,canonical,named⟩ := ProducerOmegaPeriod.actual_name pre live raw
  have cmp := OmegaGridGenerations.waiting pre live d
  rw [OmegaGridGenerations.named_choice (RefState.initialNet_of_steps pre) id named] at cmp
  apply Iff.trans _ cmp
  rw [CompleteKeyDecisions.at_key id,RefState.initialNet_of_steps pre]
  exact ⟨fun ⟨xs,w,both⟩ => ((selected canonical).mp both).2.2,
    fun choice => ⟨_,_,(selected canonical).mpr ⟨rfl,rfl,choice⟩⟩⟩

theorem agreement : SourceAllowedRuns.AgreesFrom seed (SourceTableSemantics.Fires reader omega)
    (RefFire FrontCopyFanHistory.compareRequests) := by
  intro l r pre f u
  constructor
  · rintro ⟨⟨_,fired⟩,just⟩
    exact SourcePrefixReplay.switch_step fired fun d answer =>
      ((waiting pre (SourcePrefixReplay.fan_active fired answer) d).mp (just d answer)).symm
  · intro fired
    exact SourceTableSemantics.of_justified fired fun d answer =>
      (waiting pre (SourcePrefixReplay.fan_active fired answer) d).mpr (SourceTableReference.recorded fired answer).symm

theorem all_schedules : Schedule.Trace (SourceTableSemantics.Fires reader omega) fs seed r ↔
    Schedule.Trace (RefFire FrontCopyFanHistory.compareRequests) fs seed r := agreement.traces .nil

theorem all_maximal_diverge : Schedule.InfiniteRun (Schedule.Unlabelled (SourceTableSemantics.Fires reader omega)) seed ∧
    ∀ {out}, Schedule.MaximalRun (Schedule.Unlabelled (SourceTableSemantics.Fires reader omega)) seed out → out = none := by
  constructor
  · have inf := agreement.maximal.mpr (Schedule.MaximalRun.infinite FrontCopyOmegaLoop.reference_all_diverge.1)
    cases inf with | infinite path => exact path
  · exact fun run => FrontCopyOmegaLoop.reference_all_diverge.2 (agreement.maximal.mp run)

end S8S10.PortOrigin.OmegaCommHistories
