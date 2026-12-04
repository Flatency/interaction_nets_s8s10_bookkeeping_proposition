import S8S10.NestedSpreadExample
import S8S10.SpreadCopyReplay

namespace S8S10.PortOrigin.SpreadCopyExample

open NestedSpreadExample (source encounter reached)
open SpreadCopyMeeting (locate covered)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace Terminal MaximalRun)

theorem closed : source.Closed := by simp [source,NestedSpreadRecognition.projection,Term.Closed,Term.Scoped]

private def pos (b : Bool) := if b then 18 else 22
private def neg (b : Bool) := if b then 31 else 35
def afterParent := (ReferenceDriver.next compareRequests encounter).get (by decide +kernel)
theorem parent :
    RefStep compareRequests encounter afterParent ∧ (afterParent.past.head?.map (·.action.pairing)) = some (some true) ∧
    ∀ b, (locate encounter (pos b) (neg b)).isNone ∧
      ¬ HistoryOracle.LiveFan encounter (pos b) (neg b) := by
  refine ⟨ReferenceDriver.next_step (Option.some_get _).symm,by decide +kernel,?_⟩
  intro b
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  cases b <;> decide +kernel

theorem parent_reached : Steps (RefStep compareRequests) 11 NestedSpreadExample.start afterParent :=
  reached.snoc parent.1

private theorem present (b : Bool) : (locate afterParent (pos b) (neg b)).isSome := by
  cases b <;> decide +kernel
def site (b : Bool) := (locate afterParent (pos b) (neg b)).get (present b)

/-- The two deeper active pairs come from different copies of the same
    source lambdas. Each site's negative input was a generated body front. -/
theorem children (b : Bool) :
    (NestedSpreadRecognition.locate afterParent (pos b) (neg b)).isNone ∧
    (site b).pos.obj.location = [.arg] ∧ (site b).neg.obj.location = [.arg,.body] ∧
    (site b).pos.path = [(6,b)] ∧ (site b).neg.path = [(6,b)] ∧
    SpreadCopyMeeting.query afterParent (pos b) (neg b) = some true ∧
    ∀ {fs u}, Trace (RefFire compareRequests) fs afterParent u →
      NestedSpreadAncestry.Keeps (pos b) fs → NestedSpreadAncestry.Keeps (neg b) fs →
      locate u (pos b) (neg b) = some (site b) ∧
        NestedSpreadReplay.Crosses u (pos b) (neg b) true SpreadCopyMeeting.oracle := by
  have hit : locate afterParent (pos b) (neg b) = some (site b) := (Option.some_get _).symm
  refine ⟨by cases b <;> decide +kernel,by cases b <;> decide +kernel,by cases b <;> decide +kernel,
    by cases b <;> decide +kernel,by cases b <;> decide +kernel,SpreadCopyMeeting.answer closed parent_reached hit,?_⟩
  intro fs u delay hp hn
  have found := SpreadCopyMeeting.waits closed parent_reached hit delay hp hn
  obtain ⟨_,path,_⟩ := parent_reached.labels
  exact ⟨found,SpreadCopyMeeting.cross closed (path.append delay).steps found⟩

private theorem fire_at (pre : Steps (RefStep compareRequests) k NestedSpreadExample.start r)
    (hit : locate r p n = some m) : ∃ f u, RefFire compareRequests r f u ∧
      f.positiveId = p ∧ f.negativeId = n ∧ f.action.pairing = some true := by
  have live := (SpreadCopyMeeting.located closed pre hit).2.2.2.1
  obtain ⟨_,rhs⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl (compareRequests r p n))
  exact ⟨_,_,RefFire.fire live rhs,rfl,rfl,congrArg some (SpreadCopyMeeting.candidate closed pre hit)⟩

/-- Actually fire the left child and then the right child, or vice versa.
    The second lookup has the same source description as before the first ANN. -/
theorem both_orders (b : Bool) : ∃ f u g v, RefFire compareRequests afterParent f u ∧
    RefFire compareRequests u g v ∧ f.positiveId = pos b ∧ f.negativeId = neg b ∧
    g.positiveId = pos (!b) ∧ g.negativeId = neg (!b) ∧
    f.action.pairing = some true ∧ g.action.pairing = some true ∧
    locate u (pos (!b)) (neg (!b)) = some (site (!b)) := by
  obtain ⟨f,u,one,fp,fn,ann⟩ := fire_at parent_reached (Option.some_get (present b)).symm
  have after_ := parent_reached.snoc (show RefStep compareRequests _ _ from ⟨_,one⟩)
  have kept (i : Nat) (hp : i ≠ pos b) (hn : i ≠ neg b) : NestedSpreadAncestry.Keeps i [f] := by
    intro e he
    cases List.mem_singleton.mp he
    exact ⟨fp ▸ hp,fn ▸ hn⟩
  have next := SpreadCopyMeeting.waits closed parent_reached (Option.some_get (present (!b))).symm (.cons one .nil)
    (kept _ (by cases b <;> decide) (by cases b <;> decide)) (kept _ (by cases b <;> decide) (by cases b <;> decide))
  obtain ⟨g,v,two,gp,gn,ann'⟩ := fire_at after_ next
  exact ⟨f,u,g,v,one,two,fp,fn,gp,gn,ann,ann',next⟩

def marks (a b c d : Bool) : Placement := fun p =>
  if p = [] then a else if p = [.fn,.body] then b else if p = [.fn,.body,.fn] then c else d

def canonical (A : Placement) := marks (A []) (A [.fn,.body]) (A [.fn,.body,.fn]) (A [.fn,.body,.fn,.arg])

private theorem placement (A : Placement) : refInit A source = refInit (canonical A) source := by
  have ok : SourcePlacementRecovery.Agrees A (canonical A) [] source :=
    ⟨rfl,⟨rfl,⟨rfl,trivial,⟨rfl,trivial,trivial⟩⟩,trivial⟩,trivial⟩
  simp only [refInit,compileRoot,rootFragment,SourcePlacementRecovery.emit_eq _ _ _ _ ok]

private def count (a b c d : Bool) := 26 + (!a).toNat + (!b).toNat + (!c).toNat + (!d).toNat
def work (A : Placement) := count (A []) (A [.fn,.body]) (A [.fn,.body,.fn]) (A [.fn,.body,.fn,.arg])

abbrev nf := NestedProjectionTerminal.normalForm
theorem normal : source.NormalFormOf nf := Term.normalizeFor_sound (fuel := 8) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked (a b c d : Bool) :
    (ReferenceDriver.finish? compareRequests (count a b c d) (refInit (marks a b c d) source)).map
      (fun r => (r.past.length, covered r.past,r.past.countP (fun f => f.action.pairing.isSome),
        Readback.readAt r.net 10 [] (.pin 0))) = some (count a b c d,true,3,some nf) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

/-- The three actual encounters on the driver trace are all source-certified,
    independently of all four placement choices and every fallback. -/
theorem finish (A : Placement) :
    ∃ r fs, ReferenceDriver.finish? compareRequests (work A) (refInit A source) = some r ∧
      Trace (RefFire compareRequests) fs (refInit A source) r ∧ fs.length = work A ∧
      r.past.countP (fun f => f.action.pairing.isSome) = 3 ∧ Terminal (RefStep compareRequests) r ∧
      ReadsRoot r.net nf ∧ ∀ fallback, Trace (RefFire (SpreadCopyMeeting.oracle fallback)) fs (refInit A source) r := by
  have h := checked (A []) (A [.fn,.body]) (A [.fn,.body,.fn]) (A [.fn,.body,.fn,.arg])
  change (ReferenceDriver.finish? compareRequests (work A) (refInit (canonical A) source)).map _ = _ at h
  rw [← placement A] at h
  obtain ⟨r,done_,res⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨len,ok,three,read⟩ := (show _ ∧ _ ∧ _ ∧ _ from by simpa only [Prod.mk.injEq] using res)
  obtain ⟨⟨_,_,steps⟩,stop⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,tr,_⟩ := steps.labels
  have past : r.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace tr
  rw [past,List.length_reverse] at len
  exact ⟨r,fs,done_,tr,len,three,stop,⟨10,read⟩,SpreadCopyMeeting.replay closed (.nil) tr ok⟩

private abbrev machine := FrontCopyMachine.implementation
abbrev start (A : Placement) := S8S10.start machine A source closed

theorem all_maximal (A : Placement) :
    ∃ h, Steps (RunStep machine) (work A) (start A) h ∧ Terminal (RunStep machine) h ∧
      (∀ v, AmbientCopySpec.physical h.val v ↔ nf = v) ∧
      (∀ out, MaximalRun (RunStep machine) (start A) out → out = some (work A,h)) ∧
      ∀ cs g, Trace (LiveFire machine) cs (start A) g → Terminal (RunStep machine) g →
        Cost.work (managerCount (machine.initial A source)) cs = work A := by
  obtain ⟨r,fs,_,tr,len,_,stop,read,_⟩ := finish A
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  have run := len ▸ tr.steps
  obtain ⟨h,path,rel⟩ := sim.replay_length FrontCopyMachine.commit_visible (sim.initial A source closed) run
  have final := sim.coupled_halt FrontCopyMachine.commit_visible rel stop
  exact ⟨h,path,final,fun _ => (sim.observe rel final _).trans (AmbientCopySpec.of_ordinary read),
    fun _ => Schedule.maximalOutcome sim.diamond path final,
    fun _ _ trace halt => FrontCopyFanRefinement.work_eq_reference closed run stop trace halt⟩

end S8S10.PortOrigin.SpreadCopyExample
