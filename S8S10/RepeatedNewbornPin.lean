import S8S10.RepeatedAllScheduleContacts
import S8S10.RepeatedNextContact

namespace S8S10.PortOrigin.RepeatedNewbornPin

open Schedule (Steps)
open FrontCopyFanHistory (compareRequests)
open HistoryOracle (LiveFan)
open RepeatedTrace (initial)
open RepeatedAllScheduleContacts (live_class)

/-- Read just the producing interaction and its output pin on the positive
    principal. The other principal and the current interaction are not inputs. -/
def outputUse : SocketCausality.Tree → Option Bool
  | .output action slot _ _ =>
    if action = actionOf .dupPos .dupNeg false then
      if slot = 2 then some false else if slot = 3 then some true else none
    else none
  | .input _ => none

private theorem output_checked : ∀ (i : Fin 6) (use : Bool),
    outputUse (RepeatedAllScheduleContacts.producer i).1 = some use →
      let c := RepeatedAllScheduleContacts.donor i
      FrozenFanContact.locate c.state c.positive c.negative = some (RepeatedNewbornObservation.sourceSite use) := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

/-- Identify the newborn by its own producer alone. The negative principal's
    LAPP operand and the lexical owner of each of its two arms are conclusions. -/
theorem newborn (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (pin : (SocketCausality.atNode r p .dupPos).bind outputUse = some use) :
    let site := RepeatedNewbornObservation.sourceSite use
    FrozenFanContact.locate r p n = some site ∧
    (∀ i j call, RepeatedOperandInterval.cell r p n i j = some
      [(Lineage.inserted (RepeatedBinderHistory.positive i) (RepeatedBinderHistory.negative use),
        Lineage.inserted (RepeatedBinderHistory.positive call) RepeatedBinderHistory.xBinder)] ↔
          i = j ∧ call = i) ∧
    (∀ d, PreservesBinding (BindingChoice.binding (site.cell
      (FiniteSourceHistory.initial RepeatedSource.source))) d ↔ d = true) ∧
    ∀ observers rem, NestedSpreadReplay.Crosses r p n true (fun _ => PublicPrefixReplay.reference observers rem) := by
  obtain ⟨i,key,hit⟩ := live_class pre live
  rw [(ProducerBindingTransport.key_iff.mp key).1,Option.bind_some] at pin
  have loc := (RepeatedAllScheduleContacts.frozen_at pre live hit).trans (output_checked i use pin)
  exact ⟨loc,(RepeatedNextContact.newborn_by_origin pre loc).2⟩

end S8S10.PortOrigin.RepeatedNewbornPin
