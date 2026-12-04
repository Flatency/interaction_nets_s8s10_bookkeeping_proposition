import S8S10.CommPortBindings
import S8S10.ProducerPortFamilies

namespace S8S10.PortOrigin.FrozenOperandPortBindings

open Source (Addr)
open Development (Marked)
open CompleteMeetingKeys (Key)
open CompletePortLamping (Arm PortMap ports graphReports)
open FiniteSourceHistory (run initial)
open ProducerShellFrontier (firstKey operandKey)
open OmegaAuditedOrigins (g seed)
open OmegaPrefixReplay (conservative)
open ReferenceExamples (omega)
open SourceTableSemantics (Justifies Fires)

/-- Reuse the existing syntax, fork and LAPP socket interpretations.
    COMM children inherit the two intersecting parent arms. -/
abbrev base := ProducerPortFamilies.map

abbrev map := CommPortBindings.map base
abbrev reader := CompleteKeyReference.reader (graphReports map)

private theorem closed : omega.Closed := by
  simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

theorem first_ports : ports map omega g firstKey xs s = ports ProducerForkPorts.map omega g firstKey xs s := rfl

theorem first_report : graphReports map omega g firstKey xs w ↔
    graphReports ProducerForkPorts.map omega g firstKey xs w := by
  unfold graphReports CompletePortLamping.reports
  simp only [first_ports]

/-- The coordinates come separately from two native producer trees.
    They may name different operand sockets. -/
def operands (col arg : Bool) : Key := ((operandKey col).1,(operandKey arg).2)

private theorem first_column (col : Bool) :
    (operandKey col).1 = CommPortBindings.column firstKey.1 firstKey.2 col := by cases col <;> rfl

private theorem missing (k : Nat) (ne : k ≠ 1) (col arg : Bool) :
    (ports map omega g (operands col arg) xs (OmegaDynamicSource.call k).term).positive false = none := by
  change CommPortBindings.map base omega g true (operandKey col).1 xs _ false = none
  rw [first_column,CommPortBindings.column_arm]
  have off := ProducerForkPorts.first_positive_missing (xs := xs) k ne
  change CommPortBindings.map base omega g true firstKey.1 xs (OmegaDynamicSource.call k).term false = none at off
  rw [off]
  rfl

/-- All four ordered lists, including the empty off-diagonal cells, follow
    from the two independent arm queries on this finite substitution. -/
theorem operand_rows (col arg : Bool) : graphReports map omega g (operands col arg) [[]]
    (OmegaGenerationReport.frozenRows 0 col arg) := by
  apply (CompletePortLamping.reports_iff map closed).mpr
  refine ⟨(OmegaDynamicSource.call 1).term,OmegaDynamicSource.source_history 1,?_⟩
  rw [ProducerShellRows.fast_eq]
  funext i j
  cases col <;> cases arg <;> cases i <;> cases j <;> decide +kernel

private theorem support (col arg d : Bool) :
    BindingChoice.select (OmegaGenerationReport.frozenRows 0 col arg) = some d ↔ col = arg ∧ d = true := by
  cases col <;> cases arg <;> cases d <;> decide

/-- Quantifies over every legal finite source development, including those
    that unfold Ω arbitrarily many times. No terminal source cut is used. -/
theorem operand_script (col arg d : Bool) :
    (∃ w, graphReports map omega g (operands col arg) xs w ∧ BindingChoice.select w = some d) ↔
      xs = [[]] ∧ col = arg ∧ d = true := by
  constructor
  · rintro ⟨w,⟨s,ran,rfl⟩,choose⟩
    have legal : run (OmegaDynamicSource.call 0).term xs = some s := ran
    obtain ⟨roots,snapshot⟩ := OmegaDynamicSource.legal_suffix legal
    simp only [Nat.zero_add] at snapshot
    subst s
    by_cases one : xs.length = 1
    · have script : xs = [[]] := by rw [one] at roots; exact roots
      subst xs
      obtain ⟨u,other,contents⟩ := operand_rows col arg
      rw [other] at ran
      cases Option.some.inj ran
      exact ⟨rfl,(support col arg d).mp (contents ▸ choose)⟩
    · have full := ((BindingChoice.select_eq_some_iff ..).mp choose).1 false false
      simp [CompletePortLamping.table,missing xs.length one] at full
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨_,operand_rows col col,(support col col true).mpr ⟨rfl,rfl⟩⟩

/-- Physical allocation numbers and unrelated schedule steps may differ
    between prefixes exposing these producer names. -/
theorem operand_at_key (initEq : r.initialNet = g)
    (named : CompleteMeetingKeys.key omega r p n = some (operands col arg)) (d : Bool) :
    Justifies reader omega r p n d ↔ col = arg ∧ d = true := by
  constructor
  · rintro ⟨xs,w,⟨key,id,read⟩,choose⟩
    cases Option.some.inj (id.symm.trans named)
    exact ((operand_script col arg d).mp ⟨w,initEq ▸ read,choose⟩).2
  · rintro ⟨rfl,rfl⟩
    exact ⟨[[]],_,⟨_,named,initEq.symm ▸ operand_rows col col⟩,(support col col true).mpr ⟨rfl,rfl⟩⟩

theorem actual_operands (d : Bool) :
    (Justifies reader omega (conservative 8) 25 18 d ↔ d = true) ∧
    (Justifies reader omega (conservative 9) 24 19 d ↔ d = true) := by
  constructor
  · simpa using operand_at_key (col := true) (arg := true) rfl ProducerShellFrontier.operand_names.1 d
  · simpa using operand_at_key (col := false) (arg := false) rfl ProducerShellFrontier.operand_names.2 d

private theorem initial_prefix :
    Schedule.Trace (Fires reader omega) (conservative 8).past.reverse seed (conservative 8) := by
  apply SourceTableSemantics.realize (OmegaPrefixReplay.conservative_trace 8)
  intro c mem
  change c ∈ TraceSourceJoin.contacts [] (conservative 8).past.reverse at mem
  have names : (TraceSourceJoin.contacts [] (conservative 8).past.reverse).map
      (fun a => (CompleteMeetingKeys.key omega a.state a.positive a.negative,a.answer)) =
      [(some firstKey,false)] := by decide +kernel
  have at_ := List.mem_map_of_mem (f := fun a : SourceHistoryJoin.Contact =>
    (CompleteMeetingKeys.key omega a.state a.positive a.negative,a.answer)) mem
  rw [names,List.mem_singleton,Prod.mk.injEq] at at_
  obtain ⟨_,before⟩ := TraceSourceJoin.reached (seed := seed) .nil (OmegaPrefixReplay.conservative_trace 8) c mem
  exact ⟨[[]],_,⟨firstKey,at_.1,by rw [RefState.initialNet_of_steps before]; exact first_report.mpr ProducerForkPorts.first_rows⟩,
    by rw [at_.2]; rfl⟩

def move (b : Bool) : Trace.Move := ⟨if b then 25 else 24,if b then 18 else 19,.dupPos,.dupNeg⟩
abbrev stepTo (r : RefState) (b : Bool) := NativeCoverageTree.next (fun _ _ _ => true) r (move b)
abbrev frame (r : RefState) (b : Bool) :=
  frameOf (fun _ _ _ => true) r (move b).i (move b).j .dupPos .dupNeg

private theorem advance (b : Bool) (initEq : r.initialNet = g) (enabled : move b ∈ First.moves r.net)
    (named : CompleteMeetingKeys.key omega r (move b).i (move b).j = some (operands b b)) :
    Fires reader omega r (frame r b) (stepTo r b) := by
  apply SourceTableSemantics.of_justified (NativeCoverageTree.next_fire enabled)
  intro d picked
  exact (operand_at_key initEq named d).mpr ⟨rfl,(Option.some.inj picked).symm⟩

/-- Either exposed operand can be chosen first. The source report admits
    every step of the corresponding ten-interaction prefix; the second
    operand is reidentified by its producer name in the intermediate net. -/
theorem either_order (b : Bool) :
    let start := conservative 8
    let middle := stepTo start b
    let finish := stepTo middle (!b)
    Schedule.Trace (Fires reader omega)
      (start.past.reverse ++ [frame start b,frame middle (!b)]) seed finish ∧
    CompleteMeetingKeys.key omega middle (move (!b)).i (move (!b)).j = some (operands (!b) (!b)) := by
  dsimp only
  have first : move b ∈ First.moves (conservative 8).net := by cases b <;> decide +kernel
  have second : move (!b) ∈ First.moves (stepTo (conservative 8) b).net := by cases b <;> decide +kernel
  have before : CompleteMeetingKeys.key omega (conservative 8) (move b).i (move b).j = some (operands b b) := by
    cases b <;> decide +kernel
  have after_ : CompleteMeetingKeys.key omega (stepTo (conservative 8) b) (move (!b)).i (move (!b)).j =
      some (operands (!b) (!b)) := by cases b <;> decide +kernel
  have firstFire := advance b (r := conservative 8) rfl first before
  have nextFire := advance (!b) (r := stepTo (conservative 8) b) rfl second after_
  exact ⟨initial_prefix.append (.cons firstFire (.cons nextFire .nil)),after_⟩

end S8S10.PortOrigin.FrozenOperandPortBindings
