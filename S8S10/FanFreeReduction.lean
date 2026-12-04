import S8S10.FixedReference

namespace S8S10

/-- Includes disconnected components as well as the subnet at the root. -/
def FanFree (g : Net Tag) : Prop :=
  ∀ i t, (i,t) ∈ g.nodes → t ≠ .dupPos ∧ t ≠ .dupNeg

namespace FanFree

private theorem patch (a b : Tag) (bit : Bool)
    (ha : a ≠ .dupPos ∧ a ≠ .dupNeg) (hb : b ≠ .dupPos ∧ b ≠ .dupNeg)
    (chosen : nativeRhs bit a b = some rhs) : FanFree rhs := by
  have table : (nativeRhs bit a b).all (fun h => h.nodes.all fun v =>
      v.2 != .dupPos && v.2 != .dupNeg) := by
    cases a <;> cases b <;> cases bit <;> first | decide +kernel | simp_all
  rw [chosen] at table
  intro i t mem
  simpa using List.all_eq_true.mp table (i,t) mem

theorem fire (free : FanFree r.net) (step : RefFire o r f u) :
    FanFree u.net ∧ f.action.pairing = none := by
  cases step with
  | @fire i j a b rhs active chosen =>
    have ha := free i a active.2.1
    have hb := free j b active.2.2.1
    refine ⟨?_,by simp [frameOf,actionOf,ha.1]⟩
    intro n tag live
    rcases List.mem_append.mp live with kept | fresh
    · exact free _ _ (List.mem_filter.mp kept).1
    · obtain ⟨⟨offset,t⟩,inside,eq⟩ := List.mem_map.mp fresh
      cases eq
      exact patch a b _ ha hb chosen _ _ inside

theorem trace (free : FanFree r.net) (run : Schedule.Trace (RefFire o) fs r s) :
    FanFree s.net ∧ ∀ f ∈ fs, f.action.pairing = none := by
  induction run with
  | nil => exact ⟨free,by simp⟩
  | cons edge _ ih =>
    obtain ⟨next,off⟩ := fire free edge
    obtain ⟨final,rest⟩ := ih next
    exact ⟨final,by simpa [off] using rest⟩

/-- The full intermediate nets, selected principals and recorded frames
    are identical under arbitrary, even history-sensitive, answers. -/
theorem trace_iff (free : FanFree r.net) (o o' : Oracle) :
    Schedule.Trace (RefFire o) fs r s ↔ Schedule.Trace (RefFire o') fs r s :=
  ⟨fun h => FixedReference.switch_trace h (trace free h).2 o',
   fun h => FixedReference.switch_trace h (trace free h).2 o⟩

end FanFree
end S8S10
