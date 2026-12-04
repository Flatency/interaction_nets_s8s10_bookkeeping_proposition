import S8S10.PortOriginFirstPartD

/-! The public first-meeting result keeps its original statement and checker.
`PortOriginFirstCore` contains the original reusable definitions and soundness
lemmas. The certificate parts bound each kernel reduction and import each other
in sequence, so ordinary Lake builds do not run those checks concurrently.

Regenerate or byte-check the explicit proof source with
`lake env lean --run S8S10/PortOriginFirstGenerate.lean --write` / `--check`.
Generation does not validate the theorem: build `S8S10.PortOriginFirst`, then
`S8S10.PortOriginFirstAudit` for its transitive axiom report.
-/

namespace S8S10.PortOrigin.First

/-- The original exhaustive check, assembled from independently kernel-checked
subtrees. Every internal node proves equality with its complete move list. -/
private theorem open_certificate : check openGoal 11 Trace.openStart = true :=
  Certificate.certificate_

theorem open_all (o : Oracle) :
    Certified o (fun r i j => openGoal r i j = true) 11 Trace.openStart :=
  check_sound open_certificate o

theorem open_first (o : Oracle) (pre : Schedule.Steps (Before o) n Trace.openStart r)
    (active : ActiveAt nativeSignature r.net i j .dupPos .dupNeg) :
    n ≤ 11 ∧ decode Trace.openStart.net (.port 0 0) Source.openSource r i j = some openOrigins := by
  obtain ⟨bound,good⟩ := (open_all o).at_first pre active
  exact ⟨bound, by simpa [openGoal] using good⟩

end S8S10.PortOrigin.First
