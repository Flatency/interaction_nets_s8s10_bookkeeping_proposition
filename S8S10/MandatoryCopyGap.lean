import S8S10.HiddenCutGap
import S8S10.ResidualCutStandard

namespace S8S10.PortOrigin.MandatoryCopyGap

open ReferenceExamples (idTerm dupTerm)
open HiddenCutGap (eager operand result)
open FiniteSourceHistory (initial run step)
open SourceReportSchedules (Selects reader)
open ResidualCutReference (reports)
open ProducerBindingTransport (key Key)
open SourceTableSemantics (Fires Justifies)
open Schedule (Trace)

/-- The first redex duplicates I. Neither D nor F is in its argument. -/
def body : Term := .app (.app (.var 0) (.var 0)) dupTerm
def source : Term := .app (.app (.lam body) idTerm) operand
abbrev seed := refInit eager source
abbrev g := compileRoot eager source

theorem closed : source.Closed := by simp [source,body,operand,dupTerm,idTerm,Term.Closed,Term.Scoped]
theorem normalized : source.NormalFormOf result := by
  apply LampingFrozenCompleteness.normalFormOf_iff.mpr
  refine ⟨rfl,5,.cons (show source.nextBeta = some (.app (.app (.app idTerm idTerm) dupTerm) operand) from rfl) ?_⟩
  exact .cons (show (Term.app (.app (.app idTerm idTerm) dupTerm) operand).nextBeta = some HiddenCutGap.source from rfl)
    (.cons (show HiddenCutGap.source.nextBeta = some (.app dupTerm operand) from rfl)
      (.cons (show (Term.app dupTerm operand).nextBeta = some (.app operand operand) from rfl)
        (.cons (show (Term.app operand operand).nextBeta = some result from rfl) .nil)))

/-- This is a necessity on *all* ordinary source scripts, not an observation
    about the one deterministic native driver used for the witness. -/
theorem affine_nil (ran : run (initial source) xs = some s)
    (aff : AffineOccurrenceTransport.affine source xs = true) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons p ps =>
    obtain ⟨u,hd,_⟩ := Option.bind_eq_some_iff.mp ran
    have only : FiniteSourceHistory.redexAddresses (initial source) = [[.fn]] := by decide +kernel
    have addr := FiniteSourceHistory.mem_redexAddresses.mpr ⟨u,hd⟩
    rw [only,List.mem_singleton] at addr
    subst p
    exact Bool.noConfusion (show false = true from aff)

def oracle : Oracle := fun _ _ _ => true
def atStep (n : Nat) := Nat.repeat (ReferenceDriver.tick oracle) n seed
abbrev endpoint := atStep 11
abbrev frames := endpoint.past.reverse
def producer := (key endpoint 16 27).get (by decide +kernel)
theorem named : key endpoint 16 27 = some producer := (Option.some_get _).symm

theorem raw (n : Nat) : Trace (RefFire oracle) (atStep n).past.reverse seed (atStep n) := by
  obtain ⟨_,steps_⟩ := ReferenceDriver.repeat_prefix oracle n seed
  obtain ⟨fs,path,_⟩ := steps_.labels
  change Trace (RefFire oracle) fs seed (atStep n) at path
  have hist : (atStep n).past = fs.reverse := by simpa only [seed,refInit,List.append_nil] using FixedReference.past_of_trace path
  exact (show (atStep n).past.reverse = fs from (congrArg List.reverse hist).trans (List.reverse_reverse _)).symm ▸ path

/-- The sole fan decision on this prefix is justified on the initial cut. -/
theorem legal : Trace (Fires (reader reports) source) frames seed endpoint := by
  apply SourceTableSemantics.realize (raw 11)
  let ok := fun (c : SourceHistoryJoin.Contact) =>
    (key c.state c.positive c.negative).any fun k => InitialCutDecision.query source g k == some c.answer
  have all_ : (TraceSourceJoin.contacts [] frames).all ok = true := by decide +kernel
  intro c mem
  obtain ⟨k,named,check⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp all_ c mem)
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil (raw 11) c mem
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps pre]
  obtain ⟨xs,w,rd,sel⟩ := (InitialCutDecision.selects_iff closed).mpr (beq_iff_eq.mp check)
  exact ⟨xs,w,.inl (.inl (.inl (.inl (.inr rd)))),sel⟩

theorem live : HistoryOracle.LiveFan endpoint 16 27 := by decide +kernel
theorem prior : (TraceSourceJoin.contacts [] frames).map (·.answer) = [true] := by decide +kernel

/-- All old readers fail, including on scripts of arbitrary length. -/
theorem no_report (xs w) : ¬ reports source g producer xs w := by
  rintro ((old|copy)|⟨pre,s,e,aff,ran,read,_,_⟩)
  · exact ReturnCoverageAudit.missing_no_report closed (by decide +kernel) old
  · have yes := (CopiedPinSeparation.pins_defined copy false false).1
    have none_ : (DynamicCopySockets.pin g producer.1 false).isSome = false := by decide +kernel
    simp [none_] at yes
  · obtain rfl := affine_nil ran aff
    cases Option.some.inj ran
    have none_ : (ResidualInitialCut.read g producer (initial source)).isNone = true := by decide +kernel
    simp [read] at none_

theorem no_answer (d : Bool) : ¬ Justifies (reader reports) source endpoint 16 27 d := by
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps (raw 11).steps]
  exact fun ⟨xs,w,rd,_⟩ => no_report xs w rd

theorem not_covered : ¬ SourceDecisionView.Covered (reader reports) ReachableSourceReference.closedInputs := by
  intro h
  let s : SourceDecisionView.Site (reader reports) ReachableSourceReference.closedInputs :=
    ⟨_,source,closed,frames,endpoint,16,27,legal,live⟩
  obtain ⟨d,yes⟩ := h s
  exact no_answer d yes

theorem no_standard (obs : ReferenceObservation) : ¬ ResidualCutStandard.Standard obs :=
  fun h => not_covered ((ResidualCutStandard.sites_iff.mp h.sites).1)

end S8S10.PortOrigin.MandatoryCopyGap
