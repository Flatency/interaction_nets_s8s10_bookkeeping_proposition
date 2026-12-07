import S8S10.NativeLamBinderPartition

namespace S8S10.PortOrigin.NativeLamBinderPartitionRegression
open NativeLamCopyPorts (lambdaCopy)
open NativeBalancedFanRead (rawRead positions)
open NativeLamDynamicFrames (Valid)
open NativeLamBinderPartition (oldPositions branchPositions)

/- The root visits the copied lambda, a retained lambda, and the copied
lambda again. The retained fan at owner 5 supplies the final binder bit.
This is a locally well-formed native net, not a compiled source history. -/
private def net (b : Bool) : Net Tag :=
  ⟨[(0,.nfrcNeg),(1,.lam),(2,.lam),(3,.dupNeg),(4,.dupPos),(5,.dupNeg),(6,.eraNeg),(7,.eraNeg)],
   [(.pin 0,.port 0 1),(.port 0 0,.port 3 1),(.port 3 0,.port 1 0),
    (.port 1 2,.port 4 0),(.port 4 1,.port 2 0),(.port 2 2,.port 3 2),
    (.port 4 2,.port 5 (b.toNat+1)),(.port 5 0,.port 1 1),
    (.port 5 ((!b).toNat+1),.port 7 0),(.port 2 1,.port 6 0)]⟩
private def old (b : Bool) : RefState := ⟨net b,[]⟩
private def oracle : Oracle := fun _ _ _ => false
private def event (b : Bool) := frameOf oracle (old b) 1 3 .lam .dupNeg
private def after (b : Bool) : RefState :=
  ⟨contract nativeSignature (net b) 1 3 .lam .dupNeg NativeLamCopyPorts.patch,[event b]⟩
private def allKey (_ : Nat) (_ : Tag) : Unit := ()
private def empty : FanContext.Context Unit := fun _ => []

private theorem wf (b : Bool) : (net b).WellFormed nativeSignature [.neg] := by
  cases b <;> unfold Net.WellFormed <;> decide +kernel

private theorem fire (b : Bool) : RefFire oracle (old b) (event b) (after b) := by
  cases b <;>
    (apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel))

private def paired : NativeLamFramePositions.Frames := [(1,9),(2,2),(1,8)]

theorem branch_partition (b : Bool) :
    Valid (old b) (event b) paired ∧
    oldPositions (event b) paired = [0,2] ∧
    branchPositions (event b) paired false = [2] ∧
    branchPositions (event b) paired true = [0] := by
  have middle : (2,Tag.lam) ∈ (old b).net.nodes := by cases b <;> decide +kernel
  exact ⟨Valid.cons (.copied true)
    (Valid.cons (.kept middle (by cases b <;> decide) (by cases b <;> decide)) (Valid.cons (.copied false) .nil)),
    rfl,rfl,rfl⟩

/-- After the actual lambda-copy patch, a formerly ambiguous root
reads by selecting one installed owner. The old failure is at every
reader fuel, not merely an exhausted finite budget. -/
theorem copy_enables_read (b : Bool) :
    RefFire oracle (old b) (event b) (after b) ∧
    (net b).WellFormed nativeSignature [.neg] ∧
    (after b).net.WellFormed nativeSignature [.neg] ∧
    (∀ fuel, rawRead (old b).net allKey fuel [] empty (.pin 0) = none) ∧
    rawRead (after b).net allKey 16 [] empty (.pin 0) =
      some (.lam (.lam (.lam (.var (if b then 0 else 2))))) := by
  refine ⟨fire b,wf b,(fire b).wellFormed (wf b),?_,?_⟩
  · intro fuel
    cases b <;> rcases fuel with _|_|_|_|_|_|_|_|_|_|fuel <;> rfl
  · cases b <;> rfl

end S8S10.PortOrigin.NativeLamBinderPartitionRegression
