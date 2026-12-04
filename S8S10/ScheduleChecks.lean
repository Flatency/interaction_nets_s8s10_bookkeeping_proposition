import S8S10.Schedule

namespace S8S10.Schedule.Checks

inductive Node where
  | start | left | right | stop
  deriving DecidableEq

inductive Edge : Node → Node → Prop where
  | sl : Edge .start .left
  | sr : Edge .start .right
  | lt : Edge .left .stop
  | rt : Edge .right .stop

private theorem square : Diamond Edge := by
  intro s a b x y
  cases x <;> cases y <;> first
    | exact Or.inl rfl
    | exact Or.inr ⟨_, .lt, .rt⟩
    | exact Or.inr ⟨_, .rt, .lt⟩

private theorem terminalStop : Terminal Edge .stop := by
  intro u h
  cases h

private theorem leftPath : Steps Edge 2 .start .stop := .cons .sl (.cons .lt .nil)

example : ∃ r, 1 + r = 2 ∧ Steps Edge r .right .stop :=
  completePrefix square leftPath terminalStop (.cons .sr .nil)

example : (∀ {k u}, Steps Edge k .start u → Terminal Edge u → u = .stop ∧ k = 2) ∧
    ¬ InfiniteRun Edge .start := randomDescent square leftPath terminalStop

-- Both branches have the same projected value, despite ending at distinct states.
private inductive Fork : Node → Node → Prop where
  | left : Fork .start .left
  | right : Fork .start .right

example : TerminalObservation Fork (fun _ => ()) .start () ∧
    MaximalRun Fork .start (some (1, .left)) ∧ MaximalRun Fork .start (some (1, .right)) ∧
    (.left : Node) ≠ .right ∧ ¬ Diamond Fork := by
  have l : Terminal Fork .left := by intro u h; cases h
  have r : Terminal Fork .right := by intro u h; cases h
  refine ⟨⟨1, .left, .cons .left .nil, l, rfl⟩, .finite (.cons .left .nil) l,
    .finite (.cons .right .nil) r, by decide, ?_⟩
  · intro d
    rcases d Fork.left Fork.right with eq | ⟨_, h, _⟩
    · contradiction
    · cases h

end S8S10.Schedule.Checks
