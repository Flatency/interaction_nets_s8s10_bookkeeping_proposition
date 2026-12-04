import S8S10.SourceReportSchedulesCore

namespace S8S10.PortOrigin.DescendantWindowSpec

open SourceReportSchedules (Reports)

/-- Other contact kinds retain their existing interpretation. The actual
    reporting prefixes can change; the sets of complete tables do not. -/
def add (W : Reports) (other : Reports) : Reports := fun t g k xs rows =>
  W t g k xs rows ∨ other t g k xs rows

end S8S10.PortOrigin.DescendantWindowSpec
