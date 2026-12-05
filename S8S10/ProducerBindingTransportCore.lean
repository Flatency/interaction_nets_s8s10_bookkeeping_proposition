import S8S10.SocketCausalityCore

namespace S8S10.PortOrigin.ProducerBindingTransport

open SocketCausality (Tree atNode)

abbrev Key := Tree × Tree

/-- Ordered principal producers. Only the ancestors' actual actions and
    output slots are present. The current step and its pairing bit are absent. -/
def key (r : RefState) (p n : Nat) : Option Key := do
  return (← atNode r p .dupPos, ← atNode r n .dupNeg)

theorem key_iff : key r p n = some k ↔
    atNode r p .dupPos = some k.1 ∧ atNode r n .dupNeg = some k.2 := by
  obtain ⟨x,y⟩ := k
  cases h : atNode r p .dupPos <;> cases j : atNode r n .dupNeg <;> simp [key,h,j]

end S8S10.PortOrigin.ProducerBindingTransport
