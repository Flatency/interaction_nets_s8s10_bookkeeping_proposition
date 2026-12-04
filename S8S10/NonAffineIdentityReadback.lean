import S8S10.AmbientCopySpec
import S8S10.AffineBeta
import S8S10.IncompatibleSourceWindows
import S8S10.NativeDriverBound

namespace S8S10.PortOrigin.NonAffineIdentityReadback

open Schedule (Steps Terminal MaximalRun)
open FrontCopyFanHistory (compareRequests)
open FrontCopyMachine (implementation)
open IncompatibleSourceWindows (source closed)

def identity : Term := .lam (.var 0)

theorem normalizes : source.NormalFormOf identity :=
  Term.normalizeFor_sound (fuel := 6) (by decide)

theorem nonaffine : ¬ source.Affine := by
  simp [source,Term.Affine,Compiler.lexicalSites]

def lambdaCopy := actionOf .lam .dupNeg false

/-- Each frozen application costs one additional step at the root or inside
    the duplicating lambda, and six additional steps in its operand. -/
def length (A : Placement) := 7 + (if A [] then 0 else 1) +
  (if A [.fn,.body] then 0 else 1) + (if A [.arg] then 0 else 6)

private def placement (a b c : Bool) : Placement
  | [] => a
  | [.fn,.body] => b
  | [.arg] => c
  | _ => false

private def summary (r : RefState) := (r.past.length, (r.past.map Frame.action).contains lambdaCopy,
  Readback.graphRoot? (graphOf r.net))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem eight (a b c : Bool) :
    let A := placement a b c
    (ReferenceDriver.finish? compareRequests 15 (refInit A source)).map summary =
      some (length A,true,some identity) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem driver (A : Placement) : ∃ r, ReferenceDriver.finish? compareRequests 15 (refInit A source) = some r ∧
    r.past.length = length A ∧ lambdaCopy ∈ r.past.map Frame.action ∧ ReadsRoot r.net identity := by
  let B := placement (A []) (A [.fn,.body]) (A [.arg])
  have agrees : SourcePlacementRecovery.Agrees B A [] source := by
    simp [source,SourcePlacementRecovery.Agrees,B,placement]
  have same : refInit B source = refInit A source := by
    simp only [refInit,compileRoot,rootFragment,SourcePlacementRecovery.emit_eq source _ _ _ agrees]
  have eqn := eight (A []) (A [.fn,.body]) (A [.arg])
  change (ReferenceDriver.finish? compareRequests 15 (refInit B source)).map summary = some (length A,true,some identity) at eqn
  rw [same] at eqn
  obtain ⟨r,done_,info⟩ := Option.map_eq_some_iff.mp eqn
  obtain ⟨len,cp,read⟩ := Prod.mk.inj info |>.imp_right Prod.mk.inj
  exact ⟨r,done_,len,List.contains_iff_mem.mp cp,(Readback.graphRoot_spec _ _).mpr read⟩

private abbrev sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
abbrev initial (A : Placement) := start implementation A source closed

/-- The charged physical witness contains a lambda/duplicator interaction.
    Its observable is precisely the independently obtained source normal form. -/
theorem certificate (A : Placement) : ∃ cs h, Schedule.Trace (LiveFire implementation) cs (initial A) h ∧
    cs.length = length A ∧ Terminal (RunStep implementation) h ∧ lambdaCopy ∈ cs.filterMap Charge.commit ∧
    ∀ v, AmbientCopySpec.physical h.val v ↔ source.NormalFormOf v := by
  obtain ⟨r,done_,len,copy,root⟩ := driver A
  obtain ⟨⟨k,_,path⟩,halt⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,tr,_⟩ := path.labels
  have hist : r.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace tr
  obtain ⟨cs,h,actual,paid,rel⟩ := sim.replayTrace tr (sim.initial A source closed)
  have stop := sim.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel halt
  have count := congrArg List.length paid
  rw [Refinement.visible_length (B := implementation) (fun e => FrontCopyMachine.commit_visible e) actual,List.length_map] at count
  refine ⟨cs,h,actual,by simpa [hist,count] using len,stop,?_,fun v => ?_⟩
  · rw [paid]
    simpa [hist] using copy
  · rw [sim.observe rel stop v,AmbientCopySpec.of_ordinary root]
    exact ⟨fun eq => eq ▸ normalizes,normalizes.unique⟩

theorem physical_maximal (schedule : MaximalRun (RunStep implementation) (initial A) out) :
    ∃ h, out = some (length A,h) ∧ ∀ v, AmbientCopySpec.physical h.val v ↔ source.NormalFormOf v := by
  obtain ⟨_,h,tr,len,stop,_,reads⟩ := certificate A
  exact ⟨h,len ▸ PhysicalSquare.maximal tr.steps stop schedule,reads⟩

theorem physical_copies (tr : Schedule.Trace (LiveFire implementation) cs (initial A) h)
    (stop : Terminal (RunStep implementation) h) : lambdaCopy ∈ cs.filterMap Charge.commit := by
  obtain ⟨_,_,known,_,halt,copy,_⟩ := certificate A
  obtain ⟨_,perm⟩ := Schedule.LabelDiamond.agrees (PhysicalSquare.labelDiamond implementation) known tr halt stop
  exact (perm.filterMap Charge.commit).mem_iff.mp copy

/-- Native histories may differ. Every maximal one contains the actual
    syntax copy, has the stated placement-dependent length, and reads I. -/
theorem native_maximal (schedule : MaximalRun (RefStep compareRequests) (refInit A source) out) :
    ∃ r, out = some (length A,r) ∧ lambdaCopy ∈ r.past.map Frame.action ∧
      ∀ v, AmbientCopySpec.reference.denotes r v ↔ source.NormalFormOf v := by
  obtain ⟨_,_,known,len,halt,copied,reads⟩ := certificate A
  cases schedule with
  | infinite infinite =>
    obtain ⟨r,done_,_⟩ := driver A
    obtain ⟨_,pre⟩ := infinite.prefixOfLength 16
    have bound := (NativeDriverBound.finish_iff_bound closed A 15).mp (by simp [done_]) _ _ pre
    omega
  | @finite k r path terminal =>
    obtain ⟨fs,tr,fslen⟩ := path.labels
    obtain ⟨ds,h,actual,paid,rel⟩ := sim.replayTrace tr (sim.initial A source closed)
    have stop := sim.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel terminal
    obtain ⟨rfl,perm⟩ := Schedule.LabelDiamond.agrees (PhysicalSquare.labelDiamond implementation) known actual halt stop
    have count := congrArg List.length paid
    rw [Refinement.visible_length (B := implementation) (fun e => FrontCopyMachine.commit_visible e) actual,List.length_map,fslen] at count
    have same := perm.length_eq
    refine ⟨r,by rw [← count,← same,len],?_,fun v => (sim.observe rel stop v).symm.trans (reads v)⟩
    have mem := (perm.filterMap Charge.commit).mem_iff.mp copied
    simpa [FixedReference.past_of_trace tr,refInit,paid] using mem

end S8S10.PortOrigin.NonAffineIdentityReadback
