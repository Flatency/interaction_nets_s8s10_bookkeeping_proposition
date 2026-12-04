import S8S10.SourceIntervalReadback

namespace S8S10.PortOrigin.IntervalRoot

/-- Only the request keys after an actual fan/fan meeting remain a parameter.
    In particular the continuation supplies no term or root answer. -/
def shared [DecidableEq K] (afterMeeting : RefState → Nat → Option K) (r : RefState) (v : Term) : Prop :=
  if SoleFanAncestry.separate r.past then SourceIntervalReadback.observation.denotes r v
  else ∃ k, LineageRootObservation.read r.net (afterMeeting r) k ⟨[],fun _ => [],.pin 0⟩ = some v

def reference [DecidableEq K] (afterMeeting : RefState → Nat → Option K) : ReferenceObservation where
  denotes r v := RetainedRoot.atRoot (graphOf r.net) (shared afterMeeting r) v
  unique := by
    intro r v w
    unfold RetainedRoot.atRoot
    split
    · exact fun a b => a.symm.trans b
    · unfold shared
      split
      · exact SourceIntervalReadback.observation.unique
      · rintro ⟨k,h⟩ ⟨m,j⟩
        exact Option.some.inj ((LineageRootObservation.read_mono h (Nat.le_max_left k m)).symm.trans
          (LineageRootObservation.read_mono j (Nat.le_max_right k m)))

variable {K : Type} [DecidableEq K] {afterMeeting : RefState → Nat → Option K}

theorem reference_of_plain (seen : ReadsRoot r.net t) : (reference afterMeeting).denotes r v ↔ t = v :=
  RetainedRoot.ordinary (bare := graphOf r.net) seen

theorem terminal_normal (closed : t.Closed) (path : Schedule.Steps (RefStep o) k (refInit A t) r)
    (halt : Schedule.Terminal (RefStep o) r) (seen : (reference afterMeeting).denotes r v) : v.normal = true := by
  change RetainedRoot.atRoot _ _ _ at seen
  cases eq : Readback.graphRoot? (graphOf r.net) with
  | some w =>
    have hit : w = v := by simpa [RetainedRoot.atRoot,eq] using seen
    exact DemandPhase.terminal_normal closed path halt
      ((Readback.graphRoot_spec (graphOf r.net) v).2 (hit ▸ eq))
  | none =>
    have routed : shared afterMeeting r v := by simpa [RetainedRoot.atRoot,eq] using seen
    unfold shared at routed
    split at routed
    · exact SourceIntervalReadback.terminal_normal closed path halt routed
    · obtain ⟨_,body⟩ := routed
      obtain ⟨phase⟩ := DemandPhase.reachable closed path
      exact KeyedTerminalNormal.normal_of_hot phase ((ref_terminal_iff o r).mp halt) phase.pin body

theorem adequate_iff (meaning : Paired) (o : Oracle) :
    ReferenceAdequate meaning o (reference afterMeeting) ↔ Answers meaning o ∧
      (∀ {A t k r}, t.Closed → Schedule.Steps (RefStep o) k (refInit A t) r →
        Schedule.Terminal (RefStep o) r →
        ∃ v, (reference afterMeeting).denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) →
        ∃ k r, Schedule.Steps (RefStep o) k (refInit allLAPP t) r ∧ Schedule.Terminal (RefStep o) r) :=
  referenceAdequate_iff_conversion meaning o (reference afterMeeting) terminal_normal

end S8S10.PortOrigin.IntervalRoot
