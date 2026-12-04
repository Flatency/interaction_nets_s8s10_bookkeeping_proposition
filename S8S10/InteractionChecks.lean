import S8S10.Persistence
import S8S10.Isomorphism

namespace S8S10.InteractionChecks

private def betaRHS : Net Tag :=
  ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩

private def cut : Net Tag :=
  ⟨[(2, .lam), (5, .app), (8, .eraPos)],
   [(.port 5 0, .port 2 0), (.port 2 1, .pin 0), (.pin 1, .port 5 1),
    (.port 2 2, .port 5 2), (.port 8 0, .pin 2)]⟩

private def reduced := contract nativeSignature cut 2 5 .lam .app betaRHS

-- The second auxiliary wire of the active pair closes into an empty wire loop.
#guard reduced.nodes == [(8, Tag.eraPos)]
#guard reduced.wires.length == 2
#guard reduced.wires.contains (.port 8 0, .pin 2)
#guard reduced.wires.contains (.pin 0, .pin 1) || reduced.wires.contains (.pin 1, .pin 0)

-- Both active pairs have a direct auxiliary link into the other pair's context.
private def connected : Net Tag :=
  ⟨[(0,.lam), (1,.app), (2,.lam), (3,.app)],
   [(.port 0 0, .port 1 0), (.port 2 0, .port 3 0),
    (.port 0 1, .port 2 2), (.port 1 1, .port 3 2),
    (.port 0 2, .pin 0), (.port 1 2, .pin 1),
    (.port 2 1, .pin 2), (.port 3 1, .pin 3)]⟩

private def beta (g : Net Tag) (i j : Nat) := contract nativeSignature g i j .lam .app betaRHS
private def pins : List Polarity := [.pos,.neg,.neg,.pos]
#guard connected.wellFormedB nativeSignature pins
#guard (beta (beta connected 0 1) 2 3).wellFormedB nativeSignature pins
#guard (beta (beta connected 2 3) 0 1).wellFormedB nativeSignature pins

private def betaTable : RuleTable Tag
  | .lam, .app => some betaRHS
  | _, _ => none

example : LocalStep nativeSignature betaTable (beta connected 0 1) (beta (beta connected 0 1) 2 3) := by
  apply fire_after_disjoint (i := 0) (j := 1) (a := Tag.lam) (b := Tag.app)
  · decide +revert
  · decide +revert
  · rfl
  · decide +revert

example : graphOf (beta (beta connected 0 1) 2 3) = graphOf (beta (beta connected 2 3) 0 1) :=
  Quot.sound (.order (.refl []) (.swap _ _ []))

end S8S10.InteractionChecks
