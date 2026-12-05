import S8S10.FixedReference

namespace S8S10.PortOrigin.LampingReadingSpec

theorem switch_at (edge : RefFire o r f s)
    (answers : ∀ d, f.action.pairing = some d → other r f.positiveId f.negativeId = d) : RefFire other r f s := by
  cases edge with
  | @fire i j a b rhs active patch =>
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fan
      have eq := answers _ rfl
      change other _ i j = o _ i j at eq
      simpa only [frameOf,eq] using (RefFire.fire (oracle := other) active (eq ▸ patch))
    · exact FixedReference.switch_nonfan (.fire active patch) (by simp [frameOf,actionOf,fan]) other

end S8S10.PortOrigin.LampingReadingSpec
