import S8S10.ProducerShellPorts
import S8S10.OmegaAuditedOriginsPublic

namespace S8S10.PortOrigin.ProducerShellFrontier
open ReferenceExamples (omega)
open OmegaAuditedOrigins (g seed Shape Names nine)
open CompleteMeetingKeys (Key key)
open SourceTableSemantics (Reader Justifies Fires)
open SourceDecisionView (Site Covered)
open ReachableSourceReference (closedInputs)
open ProducerShellPorts (fromTree)
open TotalProducerHistory (Tree)
open CompiledSiteNames (Name)
open OmegaPrefixReplay (conservative)

set_option maxRecDepth 100000

abbrev reports := CompletePortLamping.graphReports ProducerShellPorts.map
abbrev reader := CompleteKeyReference.reader reports

/-- A failure of either producer interpretation precedes every source script
    and every subsequent test of its variable-to-binder wires. -/
theorem unresolved (id : key t r p n = some nm)
    (missing : fromTree t r.initialNet true nm.1 = none ∨ fromTree t r.initialNet false nm.2 = none) :
    ∀ d, ¬ Justifies (CompleteKeyReference.reader (CompletePortLamping.reports ProducerShellPorts.map edges)) t r p n d := by
  rintro d ⟨xs,rows,⟨other,otherId,s,_,rfl⟩,selected⟩
  cases Option.some.inj (id.symm.trans otherId)
  have full := ((BindingChoice.select_eq_some_iff ..).mp selected).1 false false
  rcases missing with left | right
  · simp [CompletePortLamping.table,CompletePortLamping.ports,ProducerShellPorts.map,left] at full
  · simp [CompletePortLamping.table,CompletePortLamping.ports,ProducerShellPorts.map,right] at full

def mask (nm : Key) : Bool × Bool :=
  ((fromTree omega g true nm.1).isSome,(fromTree omega g false nm.2).isSome)

private def legacyMask (s : Shape) : Bool × Bool :=
  ((SocketRowHistory.front g s.producers.1 0).isSome,(SocketRowHistory.front g s.producers.2 1).isSome)

def expected : Shape → Bool × Bool
  | .crossing _ => (true,false)
  | .operand _ _ => (false,false)

private theorem scanned : nine.all (fun s => legacyMask s == expected s) = true := by decide +kernel

/-- A complete native name gives the same arm status in every schedule that
    exposes it. The three audited crossings have a positive lambda front. On
    the six audited operand meetings neither producer has such a front. -/
theorem nine_masks (member : s ∈ nine) (named : Names nm s) : mask nm = expected s := by
  obtain ⟨pos,atPos,tail⟩ := Option.bind_eq_some_iff.mp named
  obtain ⟨neg,atNeg,eq⟩ := Option.bind_eq_some_iff.mp tail
  change some (pos,neg) = some s.producers at eq
  have result := beq_iff_eq.mp (List.all_eq_true.mp scanned s member)
  cases eqp : s.producers with
  | mk l r =>
    rw [eqp] at eq
    cases Option.some.inj eq
    simpa [mask,legacyMask,fromTree,atPos,atNeg,eqp] using result

theorem audited (member : s ∈ nine) (pre : Schedule.Steps (RefStep o) j seed r)
    (id : key omega r p n = some nm) (named : Names nm s) :
    (∀ d, ¬ Justifies reader omega r p n d) ∧
    (∀ d, Justifies OmegaAuditedOrigins.publicReader omega r p n d ↔ s.choice = some d) := by
  have absent := congrArg Prod.snd (nine_masks member named)
  have neg : fromTree omega g false nm.2 = none := by
    cases s <;> simpa [mask,expected] using absent
  have same : r.initialNet = g := RefState.initialNet_of_steps pre
  exact ⟨unresolved id (.inr (same.symm ▸ neg)),fun _ => OmegaAuditedOrigins.public_at member pre id named⟩

/-- Enumerate actual contacts on the independent 24-frame native trace.
    The key is recovered from the waiting ports, rather than a future action;
    the comparison reader's choice comes from its audited source table. -/
theorem on_trace (hc : c ∈ OmegaAuditedOrigins.contacts) :
    ∃ (s : Shape) (nm : Key), s ∈ nine ∧ OmegaAuditedOrigins.recognize c = some s ∧
      key omega c.state c.positive c.negative = some nm ∧ Names nm s ∧
      mask nm = expected s ∧
      (∀ d, ¬ Justifies reader omega c.state c.positive c.negative d) ∧
      (∀ d, Justifies OmegaAuditedOrigins.publicReader omega c.state c.positive c.negative d ↔
        s.choice = some d) := by
  have mapped := List.mem_map_of_mem (f := OmegaAuditedOrigins.recognize) hc
  rw [OmegaAuditedOrigins.nine_contacts] at mapped
  obtain ⟨s,member,eq⟩ := List.mem_map.mp mapped
  obtain ⟨nm,id,named⟩ := OmegaAuditedOrigins.recognized hc eq.symm
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached (seed := seed) .nil
    (OmegaPrefixReplay.conservative_trace 24) c hc
  exact ⟨s,nm,member,eq.symm,id,named,nine_masks member named,audited member pre id named⟩

private abbrev fnFork : Tree Name := .input (.site [.fn] (.fork []))
private abbrev argFork : Tree Name := .input (.site [.arg] (.fork []))
private abbrev spread (slot : Nat) : Tree Name :=
  .output (actionOf .lam .dupNeg false) slot (.input (.site [.arg] .syntax)) fnFork

/-- The first crossing uses the binder-side output of copying the argument
    lambda. Its opposite producer is the argument lambda's input use fork. -/
def firstKey : Key := (spread 2,argFork)

/-- At either operand meeting the positive fan is an actual COMM child,
    while the negative fan comes from spreading the LAPP in the copied body. -/
def operandKey (arg : Bool) : Key :=
  (.output (actionOf .dupPos .dupNeg false) (if arg then 3 else 2) firstKey.1 firstKey.2,
   .output (actionOf .lapp .dupNeg false) (if arg then 2 else 3)
     (.input (.site [.arg,.body] .syntax)) (spread 3))

theorem first_name : key omega (conservative 7) 14 7 = some firstKey := by decide +kernel

theorem operand_names :
    key omega (conservative 8) 25 18 = some (operandKey true) ∧
    key omega (conservative 9) 24 19 = some (operandKey false) := by decide +kernel

/-- Exact dynamic marks on the available arm and the absence on the other
    are evaluated from the two recorded producer trees, before this firing. -/
theorem first_arms :
    fromTree omega g true firstKey.1 = some
      ⟨⟨[.arg],[[.fn,.body,.fn]]⟩,⟨[.arg],[[.fn,.body,.arg]]⟩⟩ ∧
    fromTree omega g false firstKey.2 = none := by decide +kernel

theorem operand_arms (arg : Bool) :
    fromTree omega g true (operandKey arg).1 = none ∧
    fromTree omega g false (operandKey arg).2 = none := by cases arg <;> decide +kernel

/-- Every one of the seven physical interactions before the first scheduled
    crossing is admissible under any port reader, including this partial one. -/
theorem plain_prefix (R : Reader) :
    Schedule.Trace (Fires R omega) (conservative 7).past.reverse seed (conservative 7) := by
  apply SourceTableSemantics.realize (OmegaPrefixReplay.conservative_trace 7)
  intro c member
  have empty : TraceSourceJoin.contacts [] (conservative 7).past.reverse = [] :=
    List.length_eq_zero_iff.mp (by decide +kernel)
  exact (List.not_mem_nil (empty ▸ member)).elim

theorem first_live : HistoryOracle.LiveFan (conservative 7) 14 7 := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  decide +kernel

def firstSite : Site reader closedInputs where
  term := omega
  placement := allLAPP
  allowed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped,closedInputs]
  frames := (conservative 7).past.reverse
  state := conservative 7
  positive := 14
  negative := 7
  path := plain_prefix reader
  live := first_live

/-- Both judgments concern exactly the same concrete waiting site. The
    audited marked-binding table certifies COMM, while the lambda-shell-only
    interpretation cannot fill even one column, for any source script. -/
theorem first_decision :
    (∀ d, ¬ firstSite.allows d) ∧
    (∀ d, Justifies OmegaAuditedOrigins.publicReader omega (conservative 7) 14 7 d ↔ d = false) := by
  have member : Shape.crossing 0 ∈ nine := by decide
  have named : Names firstKey (.crossing 0) := by change _ = _; decide +kernel
  have both := audited member (OmegaPrefixReplay.conservative_trace 7).steps first_name named
  exact ⟨both.1,fun d => (both.2 d).trans (by cases d <;> decide)⟩

theorem not_covered : ¬ Covered reader closedInputs := by
  intro every
  obtain ⟨d,allowed⟩ := every firstSite
  exact first_decision.1 d allowed

theorem no_contract (obs : ReferenceObservation) : ¬ CompleteKeySpecification.Contract reports obs := by
  intro spec
  obtain ⟨d,h⟩ := spec.choices firstSite
  exact first_decision.1 d ((h d).mpr rfl)

end S8S10.PortOrigin.ProducerShellFrontier

