import S8S10.Machine

namespace S8S10.PassiveGraph

private def principal : Endpoint → Bool
  | .pin _ => false
  | .port _ slot => slot == 0

/-- A wire is passive if at least one end is a boundary pin or an auxiliary port. -/
def passive (w : Wire) : Bool := !(principal w.1 && principal w.2)

theorem passive_eq_false_iff (w : Wire) :
    passive w = false ↔ ∃ i j, w = (.port i 0, .port j 0) := by
  rcases w with ⟨x,y⟩
  cases x <;> cases y <;> simp [passive,principal]

private theorem renamed (f : Nat → Nat) (w : Wire) :
    passive (renameEndpoint f w.1, renameEndpoint f w.2) = passive w := by
  rcases w with ⟨x,y⟩
  cases x <;> cases y <;> rfl

theorem presentation_invariant {g h : Net α} (s : Presentation g h) :
    g.wires.all passive = h.wires.all passive := by
  cases s with
  | rename f inv left right =>
    simp only [Net.renameNodes, List.all_map]
    congr 1
    funext w
    exact (renamed f w).symm
  | order nodes wires =>
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun ok w m => ok w (wires.mem_iff.mpr m),fun ok w m => ok w (wires.mem_iff.mp m)⟩
  | flip x y rest wires => simp [wires, passive, Bool.and_comm]

def allPassive : Graph α → Bool :=
  Quot.lift (fun g => g.wires.all passive) (fun _ _ => presentation_invariant)

theorem terminal_of_passive (B : Machine R M) (g : Net (Cell R M)) (h : g.wires.all passive) :
    Schedule.Terminal (PhysStep B) (graphOf g) := by
  rintro _ ⟨_,step⟩
  obtain ⟨raw,eq,i,j,_,_,active⟩ := step.input_active
  have same : raw.wires.all passive = g.wires.all passive := congrArg allPassive eq
  have all := List.all_eq_true.mp (same.trans h)
  obtain first | second := active.2.2.2.2.2
  · exact Bool.noConfusion (all _ first)
  · exact Bool.noConfusion (all _ second)

end S8S10.PassiveGraph
