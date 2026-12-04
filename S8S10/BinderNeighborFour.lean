import S8S10.BinderNeighborRead
import S8S10.StackReadbackLimit

namespace S8S10.PortOrigin.BinderNeighborFour

open FrontCopySoundnessTest (source placement closed normalForm)
open LastSplitDecision (policy)
open StackReadbackLimit (endState)
open BinderNeighborRead (atFuel observes decorate)
open GroupedRequestMachine (Node erase)
open AmbientCopyRead (enclosing relative record pop)
open GroupedRequestOrigins (History)
open Readback (view mate label)
open GroupedStackOrder (Key)
open Schedule (MaximalRun Steps)

abbrev raw := LastSplitRead.compact endState
abbrev terminal := graphOf (LocalFanPatch.decode policy endState)
abbrev cut : Source.Addr := [.body,.fn,.body,.arg]

/-- Obtain the lexical environment from the appropriate operand of h.
    Both binders of the Church numeral are selected by native ports. -/
private def scope (g : Net Tag) (side : Bool) : Option (List Nat × Endpoint) := do
  let .abstraction head := view g (.pin 0) | none
  let .application left right := view g (.port head 2) | none
  let operand : Endpoint ← if side then some right else do
    let .application _ arg := view g left | none
    pure arg
  let .abstraction fn := view g operand | none
  let .abstraction seed := view g (.port fn 2) | none
  return ([seed,fn,head],.port seed 2)

private def positive (g : Net Tag) (sink : Endpoint) : Option Nat := do
  let some (.port n 0) := mate g sink | none
  guard (label g n == some .dupPos)
  return n

/-- Follow the two nested APP operands in the shared numeral body.
    Return the actual cut, pending bits, neighboring binder stamp and
    branch used at the next positive fan. -/
def firstGap (small : Net Node) (side : Bool) :
    Option (Source.Addr × List Bool × Option History × Option Bool) := do
  let g := decorate small
  let bare := erase g
  let (env,sink) ← scope bare side
  let .follow (.port n 0) := view bare sink | none
  let rq ← (record g n).bind GroupedRequestOrigins.Label.request
  let ambient := enclosing g env
  let st := FanContext.push (relative ambient rq.owner,rq.cut) (GroupedStackOrder.branch bare sink) (fun _ : Key => [])
  let .application _ arg := view bare (.port n 0) | none
  let .application _ inner := view bare arg | none
  let p ← positive bare inner
  let q ← (record g p).bind GroupedRequestOrigins.Label.request
  let (b,rest) ← pop q ambient st
  let next ← positive bare (.port p (if b then 2 else 1))
  let q' ← (record g next).bind GroupedRequestOrigins.Label.request
  return (q'.cut,rest (relative ambient q'.owner,q'.cut),env.head?.bind (BinderNeighborRead.neighbor small),
    (pop q' ambient rest).map Prod.fst)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The later of the two uses of x identifies the cut. On the two paths
    the empty stack is identical; the neighbor of the actual enclosing
    seed binder identifies the corresponding occurrence of x. -/
theorem lexical_arms (side : Bool) :
    Source.usesOf source [.body,.fn] = [[.body,.fn,.body,.fn,.arg],cut] ∧
    firstGap raw side = some (cut,[],some (LastSplitRead.owner (some (cut,side))),some side) := by
  cases side <;> decide +kernel

private theorem finite_reads :
    atFuel terminal 17 = none ∧ atFuel terminal 18 = some normalForm ∧
    AmbientCopyObservation.atFuel (graphOf FrontCopySoundnessTest.terminalNet) 17 = none ∧
    AmbientCopyObservation.atFuel (graphOf FrontCopySoundnessTest.terminalNet) 18 = some normalForm := by decide +kernel

private theorem threshold {f : Nat → Option Term}
    (mono : ∀ {k m t}, f k = some t → k ≤ m → f m = some t)
    (before : f k = none) (hit : f (k+1) = some v) (depth : Nat) :
    f depth = if k < depth then some v else none := by
  split
  · next above => exact mono hit above
  · next below =>
    cases res : f depth with
    | none => rfl
    | some w => exact Option.noConfusion ((mono res (by omega : depth ≤ k)).symm.trans before)

private theorem local_terminal :
    ∃ fs, Schedule.Trace (RefFire (LocalFanPatch.oracle policy)) fs (refInit placement source) endState ∧
      fs.length = 64 ∧ Schedule.Terminal (RefStep (LocalFanPatch.oracle policy)) endState := by
  obtain ⟨r,finished,_⟩ := SharedResultCertificate.attained
  have eq : endState = r := by simp [StackReadbackLimit.endState,finished]
  have actual := ReferenceDriver.sound finished
  obtain ⟨_,_,pre⟩ := actual.1
  obtain ⟨fs,path,_⟩ := pre.labels
  have hist := FixedReference.past_of_trace path
  have logEq : endState.past.reverse = fs := by rw [eq,hist]; simp [refInit]
  have ok := StackReadbackLimit.accepted
  rw [logEq] at ok
  refine ⟨fs,eq ▸ (SourcePrefixReplay.accepts_iff path).mp ok (LocalFanPatch.oracle policy),
    (SharedResultCertificate.terminal path.steps actual.2).1,?_⟩
  exact eq ▸ (ref_terminal_iff _ _).mpr ((ref_terminal_iff _ _).mp actual.2)

attribute [local irreducible] StackReadbackLimit.endState FrontCopySoundnessTest.terminalNet

/-- Reference and physical schedules are independent. Every depth has the
    same partial result, and all terminal observations equal the source NF. -/
theorem agreement (pre : Steps (RefStep FrontCopyFanHistory.compareRequests) k (refInit placement source) r)
    (halt : Schedule.Terminal (RefStep FrontCopyFanHistory.compareRequests) r)
    (run : MaximalRun (RunStep (LocalFanPatch.implementation policy)) (start _ placement source closed) out) :
    ∃ h, out = some (64,h) ∧ k = 64 ∧
      (∀ depth, atFuel h.val depth = AmbientHistoryRead.atFuel r depth ∧
        atFuel h.val depth = if 18 ≤ depth then some normalForm else none) ∧
      (∀ v, observes h.val v ↔ source.NormalFormOf v) ∧
      ∀ {cs}, Schedule.Trace (LiveFire (LocalFanPatch.implementation policy)) cs (start _ placement source closed) h →
        Cost.work 0 cs = k := by
  obtain ⟨fs,path,len,stop⟩ := local_terminal
  obtain ⟨h,done_,rep,work⟩ := LocalFanPatch.maximal policy closed path stop run
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨other,physical,rel⟩ := sim.replay_length FrontCopyMachine.commit_visible (sim.initial _ _ closed) pre
  have stopped := sim.coupled_halt FrontCopyMachine.commit_visible rel halt
  obtain ⟨z,same,net,_⟩ := FrontCopySoundnessTest.every_physical_maximal (.finite physical stopped)
  obtain ⟨count,ident⟩ := Prod.mk.inj (Option.some.inj same)
  have refNet := rel.1.2.trans (ident.symm ▸ net : other.val = _)
  obtain ⟨lo,hi,rlo,rhi⟩ := finite_reads
  have low := threshold (f := atFuel terminal) (fun found le => AmbientCopyObservation.monotone found le) lo hi
  have high := threshold (f := AmbientCopyObservation.atFuel (graphOf FrontCopySoundnessTest.terminalNet))
    (fun found le => AmbientCopyObservation.monotone found le) rlo rhi
  have nd : (raw.nodes.map Prod.fst).Nodup := by decide +kernel
  have er := BinderNeighborRead.erase_decorate raw
  have stoppedBare : Readback.graphRoot? (graphOf endState.net) = none := by decide +kernel
  have value : observes terminal normalForm := by
    change AmbientCopySpec.physical (BinderNeighborRead.prepare terminal) normalForm
    rw [BinderNeighborRead.representative nd]
    change RetainedRoot.atRoot (graphOf (erase (decorate raw))) _ _
    simp only [er,LastSplitRead.erase,RetainedRoot.atRoot,stoppedBare]
    exact ⟨18,BinderNeighborRead.representative nd ▸ hi⟩
  refine ⟨h,len ▸ done_,count,fun depth => ?_,fun v => ?_,fun tr => by simpa only [noManagers,len,count] using work tr⟩
  · rw [rep,AmbientHistoryRead.agreement closed pre,refNet]
    exact ⟨(low depth).trans (high depth).symm,low depth⟩
  · rw [rep]
    exact ⟨fun seen => AmbientCopySpec.unique value seen ▸ FrontCopySoundnessTest.normalizes,
      fun nf => FrontCopySoundnessTest.normalizes.unique nf ▸ value⟩

end S8S10.PortOrigin.BinderNeighborFour
