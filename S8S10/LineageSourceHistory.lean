import S8S10.RepeatedEveryPrefix

namespace S8S10.PortOrigin.Lineage

/-- Port provenance reads the input syntax, graph and fired native events.
    Its result is independent of the population used by the old oracle. -/
theorem history_change_rows (I : Input) (rows : List Development.Row) (past : List Frame) :
    history { I with rows := rows } past = history I past := by
  induction past with
  | nil => rfl
  | cons f past ih => exact congrArg (transport · f) ih

theorem atPort_change_rows (I : Input) (rows : List Development.Row)
    (s : State) (node : Nat) (b : Bool) :
    atPort { I with rows := rows } s node b = atPort I s node b := by
  simp only [atPort, history_change_rows]

end S8S10.PortOrigin.Lineage

namespace S8S10.PortOrigin.RepeatedEveryPrefix

/-- Actual port extraction for the local source interpretation. No residual
    population has to be constructed, including for histories using another oracle. -/
def sourceInput : Lineage.Input :=
  ⟨RepeatedSource.source, .port 0 0, RepeatedTrace.initial.net, []⟩

theorem ports_without_rows (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (seen : RepeatedRecognition.Exposes r p n i) (b : Bool) :
    Lineage.atPort sourceInput ⟨r⟩ p b = some (RepeatedMeetings.expected .binder i b) ∧
    Lineage.atPort sourceInput ⟨r⟩ n b = some (RepeatedMeetings.expected .body i b) := by
  change Lineage.atPort { RepeatedMeetings.input with rows := [] } _ _ _ = _ ∧
    Lineage.atPort { RepeatedMeetings.input with rows := [] } _ _ _ = _
  simpa only [Lineage.atPort_change_rows] using ports pre seen b

end S8S10.PortOrigin.RepeatedEveryPrefix
