import S8S10.FixedReference

namespace S8S10.OracleTransport

/-- Agreement is required only on enabled fan pairs. All other native rules
    are independent of the queried bit. -/
theorem fire (edge : RefFire o r f u) (other : Oracle)
    (agree : ∀ i j, ActiveAt nativeSignature r.net i j .dupPos .dupNeg → other r i j = o r i j) :
    RefFire other r f u := by
  cases edge with
  | @fire i j a b rhs active patch =>
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fan
      have eq := agree i j active
      have real := RefFire.fire (oracle := other) active (eq ▸ patch)
      simpa only [frameOf,eq] using real
    · exact FixedReference.switch_nonfan (.fire active patch) (by simp [frameOf,actionOf,fan]) other

theorem trace {seed : RefState} (path : Schedule.Trace (RefFire o) fs r u) (pre : Schedule.Steps (RefStep o) k seed r)
    (agree : ∀ {j s}, Schedule.Steps (RefStep o) j seed s →
      ∀ p n, ActiveAt nativeSignature s.net p n .dupPos .dupNeg → other s p n = o s p n) :
    Schedule.Trace (RefFire other) fs r u := by
  induction path generalizing k with
  | nil => exact .nil
  | cons edge _ ih => exact .cons (fire edge _ (agree pre)) (ih (pre.snoc ⟨_,edge⟩))

end S8S10.OracleTransport
