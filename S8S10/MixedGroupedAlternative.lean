import S8S10.MixedGroupedCounterexample
import S8S10.NativeResidualRequests
import S8S10.FixedReference

namespace S8S10.PortOrigin.MixedGroupedAlternative

open MixedGroupedCounterexample (source placement script nf)
open ResidualRequestAlignment (compareRequests)
open ResidualRequestReadback (observation)
open Schedule (Trace Steps Terminal)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def initial := refInit placement source

/-- A counterfactual oracle for this one addressed firing. -/
def altered : Oracle := fun r i j =>
  if r.past.length = 47 ∧ i = 93 ∧ j = 82 then false else compareRequests r i j

private instance (g : Net Tag) (i j : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g i j a b) := by unfold ActiveAt Net.HasWire; infer_instance

private def tick (o : Oracle) (r : RefState) (ij : Nat × Nat) : Option (Frame × RefState) := do
  let (i,j) := ij
  let a ← r.net.nodes.lookup i
  let b ← r.net.nodes.lookup j
  guard (ActiveAt nativeSignature r.net i j a b)
  let rhs ← nativeRhs (o r i j) a b
  let f := frameOf o r i j a b
  return (f,⟨contract nativeSignature r.net i j a b rhs, f :: r.past⟩)

private theorem tick_sound (hit : tick o r (i,j) = some (f,u)) :
    RefFire o r f u := by
  obtain ⟨a,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨b,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,act,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rhs,patch,done_⟩ := Option.bind_eq_some_iff.mp rest
  have live : ActiveAt nativeSignature r.net i j a b := by
    by_cases h : ActiveAt nativeSignature r.net i j a b <;> simp_all [guard]
  cases done_
  exact .fire live patch

private def play (o : Oracle) : RefState → List (Nat × Nat) → Option (List Frame × RefState)
  | r,[] => some ([],r)
  | r,ij::more => do
    let (f,s) ← tick o r ij
    let (fs,u) ← play o s more
    return (f::fs,u)

private theorem played (hit : play o r xs = some (fs,u)) :
    Trace (RefFire o) fs r u ∧ fs.length = xs.length := by
  induction xs generalizing fs r with
  | nil => cases hit; exact ⟨.nil,rfl⟩
  | cons ij xs ih =>
    obtain ⟨⟨f,s⟩,edge,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨tail,u⟩,run,done_⟩ := Option.bind_eq_some_iff.mp rest
    cases done_
    obtain ⟨trace,len⟩ := ih run
    exact ⟨.cons (tick_sound edge) trace,congrArg Nat.succ len⟩

open GroupedRequestMachine (Node init erase)
open GroupedReferenceProjection (Framed)
open GroupedThreeUseRuns (sites sites_spec)

private def prefixPlay : Net Node → List (Nat × Nat) → Option (List Frame × Net Node)
  | g,[] => some ([],g)
  | g,ij::xs => do
    let s ← (sites g).find? fun s => (s.i,s.j) == ij
    let (c,h) ← s.fire g
    let a ← c.commit
    let (fs,u) ← prefixPlay h xs
    return (⟨erase g,s.i,s.j,a⟩::fs,u)

private theorem framed (hit : prefixPlay g xs = some (fs,u)) :
    Trace Framed fs g u ∧ fs.length = xs.length := by
  induction xs generalizing g fs with
  | nil => cases hit; exact ⟨.nil,rfl⟩
  | cons ij xs ih =>
    obtain ⟨s,find,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨c,h⟩,fire,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨a,commit,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨fs,u⟩,run,done_⟩ := Option.bind_eq_some_iff.mp rest
    cases done_
    obtain ⟨tail,len⟩ := ih run
    exact ⟨.cons (.fire ((sites_spec ..).mp (List.mem_of_find?_eq_some find)) fire commit) tail,congrArg Nat.succ len⟩

private def preResult := prefixPlay (init placement source) (script.take 47)
private theorem preOK : preResult.isSome := by decide +kernel
def prefixFrames := (preResult.get preOK).1
def meet : RefState := ⟨erase (preResult.get preOK).2,prefixFrames.reverse⟩

theorem original_prefix : Trace (RefFire compareRequests) prefixFrames initial meet := by
  apply ResidualRequestReadback.native_frames (A := placement) (raw := (preResult.get preOK).2)
    MixedGroupedCounterexample.closed
  exact (framed (xs := script.take 47) (g := init placement source) (fs := prefixFrames)
    (Option.some_get preOK).symm).1
theorem prefix_length : prefixFrames.length = 47 :=
  (framed (xs := script.take 47) (g := init placement source) (fs := prefixFrames)
    (u := (preResult.get preOK).2) (Option.some_get preOK).symm).2

private theorem edge_early (edge : RefFire compareRequests r f s) (before : r.past.length < 47) :
    RefFire altered r f s ∧ s.past.length = r.past.length+1 := by
  cases edge with
  | @fire i j a b rhs active patch =>
    have bit : altered r i j = compareRequests r i j := by simp [altered,Nat.ne_of_lt before]
    have same : frameOf altered r i j a b = frameOf compareRequests r i j a b := by simp [frameOf,bit]
    exact ⟨by simpa only [same] using (RefFire.fire (oracle := altered) active (bit ▸ patch)),rfl⟩

private theorem lift_prefix (path : Trace (RefFire compareRequests) fs r s)
    (early : r.past.length + fs.length ≤ 47) : Trace (RefFire altered) fs r s := by
  induction path with
  | nil => exact .nil
  | cons edge _ ih =>
    simp only [List.length_cons] at early
    obtain ⟨lift,len⟩ := edge_early edge (by omega)
    exact .cons lift (ih (by omega))

theorem changed_prefix : Trace (RefFire altered) prefixFrames initial meet :=
  lift_prefix original_prefix (by rw [prefix_length]; decide)

theorem choice : meet.past.length = 47 ∧ compareRequests meet 93 82 = true ∧ altered meet 93 82 = false := by
  have len : meet.past.length = 47 := List.length_reverse.trans prefix_length
  refine ⟨len,?_,by simp [altered,len]⟩
  unfold compareRequests ResidualRequests.keyAt
  rw [NativeResidualRequests.requestAt_history MixedGroupedCounterexample.closed original_prefix.steps]
  decide +kernel

private def branch (d : Bool) : RefState :=
  ⟨contract nativeSignature meet.net 93 82 .dupPos .dupNeg ((nativeRhs d .dupPos .dupNeg).getD default),
    ⟨meet.net,93,82,actionOf .dupPos .dupNeg d⟩ :: meet.past⟩
def annState := branch true
def commState := branch false

private theorem branch_edge {o : Oracle} {d : Bool} (bit : o meet 93 82 = d) :
    RefFire o meet (frameOf o meet 93 82 .dupPos .dupNeg) (branch d) := by
  have live : ActiveAt nativeSignature meet.net 93 82 .dupPos .dupNeg := by decide +kernel
  have rhs : nativeRhs (o meet 93 82) .dupPos .dupNeg = some ((nativeRhs d .dupPos .dupNeg).getD default) := by
    rw [bit]; cases d <;> rfl
  simpa only [branch,frameOf,bit] using RefFire.fire live rhs
theorem original_edge : RefFire compareRequests meet (frameOf compareRequests meet 93 82 .dupPos .dupNeg) annState :=
  branch_edge choice.2.1
theorem changed_edge : RefFire altered meet (frameOf altered meet 93 82 .dupPos .dupNeg) commState :=
  branch_edge choice.2.2

private def tailResult := play (FixedReference.oracle false) annState (script.drop 48)
private theorem tailOK : tailResult.isSome := by decide +kernel
def originalTailFrames := (tailResult.get tailOK).1
def originalEnd := (tailResult.get tailOK).2
theorem original_off : SoleFanAncestry.separate originalTailFrames = true := by decide +kernel
theorem original_tail : Trace (RefFire compareRequests) originalTailFrames annState originalEnd :=
  FixedReference.switch_trace (played (o := FixedReference.oracle false) (xs := script.drop 48)
    (r := annState) (fs := originalTailFrames) (u := originalEnd) (Option.some_get tailOK).symm).1
    (fun f h => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp original_off f h)) _

private def otherTail : List (Nat × Nat) :=
  [(107,86),(106,89),(96,105),(115,109),(114,112),(99,104),(118,108),(117,111)]
private def moreResult := play (FixedReference.oracle false) commState otherTail
private theorem moreOK : moreResult.isSome := by decide +kernel
def changedTailFrames := (moreResult.get moreOK).1
def changedEnd := (moreResult.get moreOK).2
theorem changed_off : SoleFanAncestry.separate changedTailFrames = true := by decide +kernel
theorem changed_tail : Trace (RefFire altered) changedTailFrames commState changedEnd :=
  FixedReference.switch_trace (played (o := FixedReference.oracle false) (xs := otherTail)
    (r := commState) (fs := changedTailFrames) (u := changedEnd) (Option.some_get moreOK).symm).1
    (fun f h => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp changed_off f h)) _

private theorem halt_of_passive (h : r.net.wires.all PassiveGraph.passive) : Terminal (RefStep o) r := by
  apply (ref_terminal_iff o r).mpr
  intro i j a b active
  rcases active.2.2.2.2.2 with w | w <;> exact Bool.noConfusion (List.all_eq_true.mp h _ w)

theorem original_halted : Terminal (RefStep compareRequests) originalEnd :=
  halt_of_passive (by decide +kernel)
theorem changed_halted : Terminal (RefStep altered) changedEnd :=
  halt_of_passive (by decide +kernel)

theorem original_bad : ¬ ∃ v, observation.denotes originalEnd v ∧ source.NormalFormOf v := by
  have path := original_prefix.append (.cons original_edge original_tail)
  obtain ⟨r,out,bad⟩ := MixedGroupedCounterexample.every_native_maximal (.finite path.steps original_halted)
  have same : originalEnd = r := congrArg Prod.snd (Option.some.inj out)
  rwa [same]

theorem changed_run : Steps (RefStep altered) 56 initial changedEnd := by
  have path := changed_prefix.append (.cons changed_edge changed_tail)
  have len : changedTailFrames.length = 8 := (played (o := FixedReference.oracle false) (xs := otherTail)
    (r := commState) (fs := changedTailFrames) (u := changedEnd) (Option.some_get moreOK).symm).2
  simpa only [List.length_append,List.length_cons,prefix_length,len] using path.steps

theorem changed_read : observation.denotes changedEnd nf := by
  have plain : Readback.graphRoot? (graphOf changedEnd.net) = none := by decide +kernel
  have many : SoleFanAncestry.separate changedEnd.past = false := by decide +kernel
  change RetainedRoot.atRoot (graphOf changedEnd.net) (IntervalRoot.shared ResidualRequests.keyAt changedEnd) nf
  simp only [RetainedRoot.atRoot,plain,IntervalRoot.shared,many,Bool.false_eq_true,if_false]
  refine ⟨40,?_⟩
  unfold ResidualRequests.keyAt
  rw [NativeResidualRequests.requestAt_history MixedGroupedCounterexample.closed changed_run]
  decide +kernel

theorem changed_source (v : Term) : observation.denotes changedEnd v ↔ source.NormalFormOf v :=
  ⟨fun hit => observation.unique changed_read hit ▸ MixedGroupedCounterexample.normalizes,
    fun nf' => MixedGroupedCounterexample.normalizes.unique nf' ▸ changed_read⟩

end S8S10.PortOrigin.MixedGroupedAlternative
