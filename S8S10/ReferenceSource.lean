import S8S10.RepeatedTrace

namespace S8S10

/-- Frames are newest first. After the last frame the accumulator holds the
    network just before the first interaction. -/
def RefState.initialNet (r : RefState) : Net Tag :=
  r.past.foldl (fun _ f => f.before) r.net

theorem RefFire.initialNet_eq (edge : RefFire o r f u) : u.initialNet = r.initialNet := by
  cases edge
  rfl

theorem RefState.initialNet_steps (pre : Schedule.Steps (RefStep o) k s r) :
    r.initialNet = s.initialNet := by
  induction pre with
  | nil => rfl
  | cons edge _ ih =>
    obtain ⟨_, fire⟩ := edge
    exact ih.trans fire.initialNet_eq

theorem RefState.initialNet_of_steps
    (pre : Schedule.Steps (RefStep o) k (⟨g, []⟩ : RefState) r) : r.initialNet = g :=
  initialNet_steps pre

theorem RefState.open_ne_repeated : PortOrigin.Trace.openStart.net ≠ RepeatedTrace.initial.net := by
  decide +kernel

theorem RefState.open_repeated_disjoint (pre : Schedule.Steps (RefStep o) k PortOrigin.Trace.openStart r)
    (pre' : Schedule.Steps (RefStep o') k' RepeatedTrace.initial r') : r ≠ r' := by
  rintro rfl
  exact open_ne_repeated ((initialNet_of_steps pre).symm.trans (initialNet_of_steps pre'))

namespace PortOrigin.Trace

private def orientedFans (g : Net Tag) (i j : Nat) : Bool :=
  decide (i ≠ j ∧ (i, Tag.dupPos) ∈ g.nodes ∧ (j, Tag.dupNeg) ∈ g.nodes)

private def fanWire (g : Net Tag) : Wire → Bool
  | (.port i 0, .port j 0) => orientedFans g i j || orientedFans g j i
  | _ => false

private theorem hasFanWire_iff {g : Net Tag} :
    (∃ w ∈ g.wires, fanWire g w = true) ↔
      ∃ i j, ActiveAt nativeSignature g i j .dupPos .dupNeg := by
  constructor
  · rintro ⟨⟨x,y⟩, wire, check⟩
    cases x with
    | pin => contradiction
    | port i s =>
      cases s with
      | succ => contradiction
      | zero =>
        cases y with
        | pin => contradiction
        | port j t =>
          cases t with
          | succ => contradiction
          | zero =>
            simp only [fanWire, Bool.or_eq_true, orientedFans, decide_eq_true_eq] at check
            rcases check with ⟨ne, pos, neg⟩ | ⟨ne, pos, neg⟩
            · exact ⟨i, j, ne, pos, neg, rfl, rfl, Or.inl wire⟩
            · exact ⟨j, i, ne, pos, neg, rfl, rfl, Or.inr wire⟩
  · rintro ⟨i, j, ne, pos, neg, _, _, fw | bw⟩
    · exact ⟨_, fw, by simp [fanWire, orientedFans, ne, pos, neg]⟩
    · exact ⟨_, bw, by simp [fanWire, orientedFans, ne, pos, neg]⟩

/-- Scan the principal-to-principal wires in the actual recorded pre-states.
    Either stored orientation of a wire may expose the fan pair. -/
def noEarlierFanB (r : RefState) : Bool :=
  !(r.past.any fun f => f.before.wires.any (fanWire f.before))

theorem noEarlierFanB_iff {r : RefState} : noEarlierFanB r = true ↔ NoEarlierFan r := by
  have none_iff (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [noEarlierFanB, none_iff, List.any_eq_true, hasFanWire_iff, NoEarlierFan,
    not_exists, not_and]

end PortOrigin.Trace
end S8S10
