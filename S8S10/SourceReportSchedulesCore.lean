import S8S10.ProducerBindingTransportCore
import S8S10.SourceTableSemanticsCore

namespace S8S10.PortOrigin.SourceReportSchedules

open ProducerBindingTransport (Key key)

/-- A relation on source histories and four-port tables, indexed by the input
    wiring and the producers of the two principals before they interact. -/
abbrev Reports := Term → Net Tag → Key → List Source.Addr → FanJointWitness.Cells → Prop

def reader (D : Reports) : SourceTableSemantics.Reader := fun t r p n ps rows =>
  ∃ k, key r p n = some k ∧ D t r.initialNet k ps rows

def Selects (D : Reports) (t : Term) (g : Net Tag) (k : Key) (b : Bool) :=
  ∃ ps rows, D t g k ps rows ∧ BindingChoice.select rows = some b

/-- Separate from coverage. A key can have no report, or reports which
    select no bit. Different histories can give the same decision. -/
def Consistent (D : Reports) := ∀ {t g k b d}, Selects D t g k b → Selects D t g k d → b = d

end S8S10.PortOrigin.SourceReportSchedules
