import S8S10.ProducerShellRows
import S8S10.CompleteOpenBindings
import S8S10.CompleteRepeatedCalls

namespace S8S10.PortOrigin.ProducerShellHistories

open FiniteSourceHistory (initial check)
open ProducerShellRows (saved reports rowCheck)
open BinaryCopyExamples (openTickets repTickets Exposed)
open CompleteKeyReference (reader)
open CompleteMeetingKeys (key Key)
open Schedule (Steps)
open Source (openSource)
open LambdaSocketRows (Sockets cells)
open ProducerShellPorts (fromTree)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem open_rows : check (rowCheck openSource openTickets) 12 (initial openSource) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem repeat_rows (c : Bool) :
    check (rowCheck RepeatedSource.source (repTickets c)) 7 (initial RepeatedSource.source) = true := by
  cases c <;> decide +kernel

end S8S10.PortOrigin.ProducerShellHistories
