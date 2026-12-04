import S8S10.GroupedSelfLive
import S8S10.FanFreeReadback

namespace S8S10.PortOrigin.GroupedSelfConsequences

open GroupedSelfLive (meeting src place nf)
open Schedule (Trace Unlabelled MaximalRun)
open SourceReportSchedules (reader Selects)
open SourceTableSemantics (Fires)
open ResidualCutReference (reports)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

abbrev seed := GroupedSelfLive.start
abbrev fires := Fires (reader reports) src
def move_ : S8S10.PortOrigin.Trace.Move := ⟨20,25,.dupPos,.dupNeg⟩
def frame (b : Bool) := frameOf (fun _ _ _ => b) meeting 20 25 .dupPos .dupNeg
def after (b : Bool) := NativeCoverageTree.next (fun _ _ _ => b) meeting move_
private def witness : Oracle := fun _ _ _ => true
def last (b : Bool) := Nat.repeat (ReferenceDriver.tick witness) (if b then 28 else 30) (after b)
def tailFrames (b : Bool) := (last b).past.reverse.drop (after b).past.length
def frames (b : Bool) := meeting.past.reverse ++ frame b :: tailFrames b

theorem native_tail (b : Bool) : Trace (RefFire witness) (tailFrames b) (after b) (last b) := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix witness (if b then 28 else 30) (after b)
  obtain ⟨fs,path,_⟩ := pre.labels
  change Trace (RefFire witness) fs (after b) (last b) at path
  have hist := FixedReference.past_of_trace path
  have eq : tailFrames b = fs := by
    rw [tailFrames,hist,List.reverse_append,List.reverse_reverse,← List.length_reverse (as := (after b).past),List.drop_left]
  exact eq.symm ▸ path

theorem terminal (b : Bool) : NoActivePair nativeSignature (last b).net := by
  apply (ref_terminal_iff witness _).mp
  apply ReferenceDriver.next_none.mp
  apply Option.isNone_iff_eq_none.mp
  cases b <;> decide +kernel

theorem ann_trace : Trace fires (frames true) seed (last true) := by
  apply (GroupedSelfLive.legal _).append
  refine .cons (GroupedSelfLive.fire true) (SourceTableSemantics.realize (native_tail true) ?_)
  intro c mem
  have empty_ : TraceSourceJoin.contacts (after true).past (tailFrames true) = [] := rfl
  change c ∈ TraceSourceJoin.contacts (after true).past (tailFrames true) at mem
  simp [empty_] at mem

theorem ann_maximal : MaximalRun (Unlabelled fires) seed (some (35,last true)) := by
  have len : (frames true).length = 35 := by decide +kernel
  apply MaximalRun.finite (len ▸ ann_trace.steps)
  rintro z ⟨f,⟨b,edge⟩,_⟩
  exact (ref_terminal_iff (fun _ _ _ => b) _).mpr (terminal true) z ⟨f,edge⟩

theorem bare_none : Readback.graphRoot? (graphOf (last true).net) = none := by decide +kernel

theorem no_positive (n : Nat) : (n,.dupPos) ∉ (last true).net.nodes := by
  have all_ : (last true).net.nodes.all (fun v => v.2 != .dupPos) = true := by decide +kernel
  exact fun h => Bool.noConfusion (List.all_eq_true.mp all_ (n,.dupPos) h)

/-- Even changing the key assignment or the search fuel cannot recover a
    root term on this terminal net. No positive fan remains anywhere. -/
theorem no_keyed_result [DecidableEq K] (keys : Nat → Option K) (fuel : Nat) (v : Term) :
    LineageRootObservation.read (last true).net keys fuel ⟨[],fun _ => [],.pin 0⟩ ≠ some v := by
  intro got
  have plain : ReadsRoot (last true).net v := ⟨fuel,FanFreeReadback.ordinary_of_keyed keys no_positive got⟩
  have hit := (Readback.graphRoot_spec (graphOf (last true).net) v).mp plain
  rw [bare_none] at hit
  contradiction

theorem no_denotation (v : Term) : ¬ ResidualRequestReadback.observation.denotes (last true) v := by
  have together : SoleFanAncestry.separate (last true).past = false := by decide +kernel
  change ¬ RetainedRoot.atRoot (graphOf (last true).net) (IntervalRoot.shared ResidualRequestAlignment.keyAt (last true)) v
  simp only [RetainedRoot.atRoot,bare_none,IntervalRoot.shared,together,Bool.false_eq_true,if_false]
  exact fun ⟨fuel,got⟩ => no_keyed_result _ fuel v got

theorem wrong_halt : src.NormalFormOf nf ∧ MaximalRun (Unlabelled fires) seed (some (35,last true)) ∧
    NoActivePair nativeSignature (last true).net ∧ ¬ ∃ v, ResidualRequestReadback.observation.denotes (last true) v :=
  ⟨GroupedSelfLive.normalized,ann_maximal,terminal true,fun ⟨v,h⟩ => no_denotation v h⟩

/-- This native continuation uses the two ANN patches after the first
    COMM. Its root reads correctly. No later source admission is asserted. -/
theorem comm_native : Trace (RefFire witness) (tailFrames false) (after false) (last false) ∧
    (frames false).length = 37 ∧ (frames false).filterMap (·.action.pairing) = [false,true,true] ∧
    NoActivePair nativeSignature (last false).net ∧
    Readback.graphRoot? (graphOf (last false).net) = some nf := by
  exact ⟨native_tail false,by decide +kernel,by decide +kernel,terminal false,by decide +kernel⟩

end S8S10.PortOrigin.GroupedSelfConsequences
