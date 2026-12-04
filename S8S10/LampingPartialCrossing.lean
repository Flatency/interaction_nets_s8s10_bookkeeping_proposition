import S8S10.LampingContactAudit
import S8S10.LocalTerminalDriver

namespace S8S10.PortOrigin.LampingPartialCrossing

open Lamping
open Source (Addr idTerm openOccurrence copyY)
open LampingPrefixMeaning (Fits Certified ReferenceTable)
open LampingProjection (encode direction)
open FrontCopyFanHistory (compareRequests)
open FiniteSourceHistory (initial step)
open Schedule (Steps)

/-- The second u is an argument of the constant function λa.I. -/
def term : Term := .app (.lam (.lam (.app (.app (.var 1) (.var 0)) (.app (.lam idTerm) (.var 1))))) Source.wTerm
private def erased : Addr := [.fn,.body,.body,.arg]
private abbrev seed := refInit Source.openPlace term
private def finish := ReferenceDriver.finish? compareRequests 80 seed
private def endpoint := finish.get (by decide +kernel)
private def contacts := TraceSourceJoin.contacts [] endpoint.past.reverse
def first := contacts[0]'(by decide +kernel)
private def pair := (ProducerBindingTransport.key first.state first.positive first.negative).get (by decide +kernel)
private theorem named : ProducerBindingTransport.key first.state first.positive first.negative = some pair := (Option.some_get _).symm

theorem reached : (∃ k, Steps (RefStep compareRequests) k seed first.state) ∧ HistoryOracle.LiveFan first.state first.positive first.negative := by
  have found : finish = some endpoint := (Option.some_get _).symm
  have full := LocalTerminalDriver.frames found
  have member : first ∈ contacts := List.getElem_mem ..
  exact ⟨TraceSourceJoin.reached (.nil (s := seed)) full first member,(TraceContactCommit.realized full first member).1⟩

def cells (i j : Bool) : Option (List (Addr × Addr)) :=
  if i then none else some [(openOccurrence false j,copyY false)]

/-- After erasing the second use the two remaining variables both bind
    to the surviving y. The off-diagonal witness alone excludes ANN. -/
theorem row_observation (pre : Steps (RefStep o) k seed r) (hit : ProducerBindingTransport.key r p n = some pair) :
    ReferenceTable term r p n cells ∧ BindingChoice.select cells = none ∧ ∀ d, Fits cells d ↔ d = false := by
  let u := (step (initial term) erased).get (by decide)
  have beta := LampingProjection.beta_at (show step (initial term) erased = some u from (Option.some_get _).symm)
  rw [FiniteSourceHistory.initial_erase] at beta
  let past := Lambda.ParallelHistory.single (Lambda.singleContraction beta)
  have whole : Lambda.CompleteDerivation past := .step (.nil _) (LampingProjection.initial_family beta)
  have ct : term.Closed := (no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)
  have base : r.initialNet = seed.net := RefState.initialNet_of_steps pre
  let st := (LampingPrefixObservation.stage term seed.net pair [erased.map direction]).get (by decide +kernel)
  have found : LampingPrefixObservation.stage term seed.net pair past.derivation.paths = some st := (Option.some_get _).symm
  have matrix : st.cells seed.net pair = cells := by funext i j; cases i <;> cases j <;> decide +kernel
  have obs : LampingPrefixObservation.observe term seed.net pair past.derivation.paths = some cells := by
    simp [LampingPrefixObservation.observe,found,matrix]
  obtain ⟨s,read⟩ := (LampingPrefixObservation.observe_iff ct whole).mp obs
  exact ⟨⟨_,hit,_,past,s,whole,base ▸ read⟩,by decide +kernel,by decide +kernel⟩

/-- The partial observation agrees with every resolved cell on every
    source prefix. There is also a complete witness before erasure. -/
theorem certified (pre : Steps (RefStep o) k seed r) (hit : ProducerBindingTransport.key r p n = some pair) :
    Certified term r p n false := by
  have pass : LampingContactAudit.check term seed.net pair [] 4 = some false := by decide +kernel
  exact LampingContactAudit.certified (Lambda.CompleteDerivation.nil (encode term)) (RefState.initialNet_of_steps pre) hit pass

theorem first_partial : ReferenceTable term first.state first.positive first.negative cells ∧
    Certified term first.state first.positive first.negative false := by
  obtain ⟨k,pre⟩ := reached.1
  exact ⟨(row_observation pre named).1,certified pre named⟩

end S8S10.PortOrigin.LampingPartialCrossing
