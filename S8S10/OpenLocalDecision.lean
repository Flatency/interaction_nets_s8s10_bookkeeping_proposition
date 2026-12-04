import S8S10.LocalRequestChoice
import S8S10.HistoryOracleFirst

namespace S8S10.PortOrigin.OpenLocalDecision

def input : Lineage.Input := ⟨Source.openSource, .port 0 0, Trace.openStart.net, []⟩

def choice (r : RefState) (p n : Nat) : Option Bool :=
  let labels := Lineage.history input r.past
  LocalRequestChoice.choose (labels.lookup p) (labels.lookup n)

private def check (r : RefState) (p n : Nat) := choice r p n == some false

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certificate : First.check check 11 Trace.openStart = true := by decide +kernel

/-- Every schedule that first exposes the open crossing brings distinct binder
    marks to the two principals. The reference bit is supplied by the four wires. -/
theorem agrees (pre : Schedule.Steps (RefStep o) k Trace.openStart r)
    (first : Trace.NoEarlierFan r) (active : HistoryOracle.LiveFan r p n) :
    choice r p n = HistoryOracle.query r p n := by
  rw [HistoryOracle.query_at_open pre first active]
  exact beq_iff_eq.mp (((First.check_sound certificate o).at_first
    (First.before_of_history pre first) active).2)

end S8S10.PortOrigin.OpenLocalDecision
