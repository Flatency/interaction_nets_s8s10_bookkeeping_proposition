import S8S10.ProducerEventFamilies
import S8S10.SourceExhaustion

namespace S8S10.PortOrigin.ProducerGroupedFanGap

open ReferenceExamples (dupTerm)
open SourceTableSemantics (Fires Justifies)
open CompleteKeyReference (reader)
open ProducerEventFamilies (reports)
open Schedule (Steps Trace)
open FrontCopyFanHistory (compareRequests)

/-- One copy request splits the three occurrences of f into a singleton
    and a pair. The duplicated D = λx. x x is itself a normal form. -/
def body : Term := .app (.app (.app (.var 0) (.var 1)) (.var 1)) (.var 1)
def source : Term := .app (.lam (.lam body)) dupTerm
def answer : Term := .lam (.app (.app (.app (.var 0) dupTerm) dupTerm) dupTerm)

theorem closed : source.Closed := by simp [source,body,dupTerm,Term.Closed,Term.Scoped]

theorem source_normal : source.NormalFormOf answer :=
  ⟨.step (.contract ..) (.refl _),rfl⟩

theorem one_beta (path : Steps Term.Beta n source t) : n ≤ 1 := by
  have ok : FiniteSourceHistory.check (fun _ => true) 1 (FiniteSourceHistory.initial source) = true := by decide
  apply SourceExhaustion.check_iff_beta.mp ok
  simpa only [FiniteSourceHistory.initial_erase] using path

abbrev seed := refInit allLAPP source
abbrev g := compileRoot allLAPP source
def state := Nat.repeat (ReferenceDriver.tick compareRequests) 20 seed

def name : CompleteMeetingKeys.Key :=
  (.output (actionOf .lam .dupNeg false) 2 (.input (.site [.arg] .syntax)) (.input (.site [.fn] (.fork []))),
   .input (.site [.arg] (.fork [])))

set_option maxRecDepth 100000

theorem reached : Trace (Fires R source) state.past.reverse seed state := by
  obtain ⟨_,path⟩ := ReferenceDriver.repeat_prefix compareRequests 20 seed
  obtain ⟨fs,tr,_⟩ := path.labels
  have hist : state.past = fs.reverse ++ [] := FixedReference.past_of_trace tr
  apply SourceTableSemantics.realize (show Trace (RefFire compareRequests) state.past.reverse seed state by simpa [hist] using tr)
  intro c mem
  have quiet : TraceSourceJoin.contacts [] state.past.reverse = [] := List.isEmpty_iff.mp (by decide +kernel)
  change c ∈ TraceSourceJoin.contacts [] state.past.reverse at mem
  simp [quiet] at mem

theorem live : HistoryOracle.LiveFan state 33 11 := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  decide +kernel

theorem at_name : CompleteMeetingKeys.key source state 33 11 = some name := by decide +kernel

/-- The concrete input splitter is already recognized by the earlier fork
    rule; the extra crossing branch does not apply at this pair. -/
theorem dispatch :
    ProducerShellPorts.fromTree source g true name.1 = none ∧
    ProducerOperandPorts.recognized source g true name.1 = false ∧
    (ProducerForkPorts.request source g name.2).isSome = true := by decide +kernel

/-- On every legal source history the old interpreter has no positive
    arm at this name. No alternative history can authorize either patch. -/
theorem missing (b : Bool) : ¬ Justifies (reader reports) source state 33 11 b := by
  rintro ⟨xs,w,⟨nm,at_,stored⟩,pick⟩
  cases Option.some.inj (at_.symm.trans at_name)
  have init_ : state.initialNet = g := by decide +kernel
  rw [init_] at stored
  have ready := ((BindingChoice.select_eq_some_iff _ _).mp pick).1 false false
  simp [ProducerEventFamilies.missing_positive closed dispatch.1 dispatch.2.1 dispatch.2.2 stored false false] at ready

abbrev legacy := ProducerBindingTransport.key state 33 11

/-- The same native producer pair determines the table in the existing
    grouped socket decoder. Both columns have one original x occurrence;
    the f rows have respectively one and two dynamic copies. -/
theorem grouped_choice :
    ∃ k w, legacy = some k ∧ BinderSocketReports.source source g k [[]] w ∧
      BinderSocketReports.computed source g k [[]] w ∧
      (∀ i j, (w i j).map List.length = some (if i then 2 else 1)) ∧ BindingChoice.select w = some false := by
  let k := legacy.get (by decide +kernel)
  let w := (BinderSocketReports.test source g k [] [] .cut).get (by decide +kernel)
  have checked : BinderSocketReports.test source g k [] [] .cut = some w := (Option.some_get _).symm
  have src : BinderSocketReports.source source g k [[]] w := BinderSocketReports.sound checked
  exact ⟨k,w,(Option.some_get _).symm,src,(BinderSocketReports.reports_iff closed).mpr src,
    by decide +kernel,by decide +kernel⟩

private def waiting : SourceDecisionView.Site (reader reports) ReachableSourceReference.closedInputs :=
  ⟨allLAPP,source,closed,_,state,33,11,reached,live⟩

theorem not_covered : ¬ SourceDecisionView.Covered (reader reports) ReachableSourceReference.closedInputs := by
  intro covers
  obtain ⟨b,just⟩ := covers waiting
  exact missing b just

theorem no_contract (obs : ReferenceObservation) : ¬ CompleteKeySpecification.Contract reports obs := by
  intro spec
  obtain ⟨b,only⟩ := spec.choices waiting
  exact missing b ((only b).mpr rfl)

end S8S10.PortOrigin.ProducerGroupedFanGap
