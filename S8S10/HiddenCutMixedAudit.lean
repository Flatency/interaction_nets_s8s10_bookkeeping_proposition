import S8S10.HiddenCutPlacements
import S8S10.HiddenCutSchedules

namespace S8S10.PortOrigin.HiddenCutMixed

open HiddenCutGap (source result closed)
open HiddenCutPlacements (place mask)
open ProducerBindingTransport (key)
open Schedule (Trace Unlabelled MaximalRun)
open ResidualCutReference (reports)
open SourceReportSchedules (Selects reader)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

abbrev ann : Oracle := fun _ _ _ => true
def stop (A : Placement) := Nat.repeat (ReferenceDriver.tick ann) 21 (refInit A source)
def steps (A : Placement) : Nat := 21 -
  ((A []).toNat + (A [.fn]).toNat + (A [.fn,.arg,.body]).toNat + 2 * (A [.arg,.body,.body]).toNat)

def checkContact (g : Net Tag) (c : SourceHistoryJoin.Contact) : Bool :=
  c.answer && (key c.state c.positive c.negative).any fun k =>
    (ResidualInitialCut.read g k HiddenCutRepair.before).any fun e =>
      BindingChoice.select (ResidualInitialCut.Exposure.rows e) == some true

def audit (A : Placement) : Bool :=
  let z := stop A
  let fs := z.past.reverse
  let cs := TraceSourceJoin.contacts [] fs
  (ReferenceDriver.next ann z).isNone && Readback.graphRoot? (graphOf z.net) == some result &&
    fs.length == steps A && cs.length == 2 && cs.all (checkContact (compileRoot A source))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem checked : ∀ m : Fin 16, audit (place m) = true := by decide +kernel


end S8S10.PortOrigin.HiddenCutMixed
