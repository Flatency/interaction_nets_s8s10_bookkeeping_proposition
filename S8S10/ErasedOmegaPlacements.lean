import S8S10.ErasedOmegaCertificate

namespace S8S10.PortOrigin.ErasedOmegaPlacements

open ErasedOmegaCertificate (source closed)
open ReferenceExamples (idTerm omega dupTerm)
open FrontCopyFanHistory (compareRequests)
open FrontCopyMachine (implementation)
open Schedule (Steps Trace Terminal MaximalRun)

/-- At least one application inside the discarded Ω is compiled as LAPP. -/
def HasLAPP (A : Placement) : Prop :=
  ¬ (A [.arg] = true ∧ A [.arg,.fn,.body] = true ∧ A [.arg,.arg,.body] = true)

structure Counts where
  steps : Nat
  ann : Nat
  comm : Nat
  beta : Nat
  deriving DecidableEq, Repr

def tally (as : List Action) : Counts :=
  ⟨as.length,as.countP (fun a => a.pairing == some true),as.countP (fun a => a.pairing == some false),
   as.countP (fun a => a.positive == .lam && a.negative == .app)⟩

/-- Number of additional native beta interactions inside the discarded
    argument for placements satisfying HasLAPP. -/
def garbageBetas (A : Placement) : Nat :=
  if A [.arg] then (if A [.arg,.fn,.body] then 2 else 1) else 0

def expected (A : Placement) : Counts :=
  let g := garbageBetas A
  ⟨14 + 6*g + (if A [] then 0 else 1),2*g,g,1+g⟩

private def placement (outer root left right : Bool) : Placement
  | [] => outer
  | [.arg] => root
  | [.arg,.fn,.body] => left
  | [.arg,.arg,.body] => right
  | _ => false

private def summary (r : RefState) := (tally (r.past.map Frame.action),Readback.graphRoot? (graphOf r.net))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fourteen (outer root left right : Bool) :
    let A := placement outer root left right
    HasLAPP A → (ReferenceDriver.finish? compareRequests 27 (refInit A source)).map summary =
      some (expected A,some idTerm) := by
  unfold HasLAPP
  cases outer <;> cases root <;> cases left <;> cases right <;> decide +kernel

theorem driver (A : Placement) (inside : HasLAPP A) :
    ∃ r, ReferenceDriver.finish? compareRequests 27 (refInit A source) = some r ∧
      tally (r.past.map Frame.action) = expected A ∧ ReadsRoot r.net idTerm := by
  let B := placement (A []) (A [.arg]) (A [.arg,.fn,.body]) (A [.arg,.arg,.body])
  have fits : SourcePlacementRecovery.Agrees B A [] source := by
    simp [B,placement,SourcePlacementRecovery.Agrees,source,idTerm,omega,dupTerm]
  have same : refInit B source = refInit A source := by
    simp only [refInit,compileRoot,rootFragment,SourcePlacementRecovery.emit_eq source _ _ _ fits]
  have cert := fourteen (A []) (A [.arg]) (A [.arg,.fn,.body]) (A [.arg,.arg,.body]) inside
  change (ReferenceDriver.finish? compareRequests 27 (refInit B source)).map summary = some (expected A,some idTerm) at cert
  rw [same] at cert
  obtain ⟨r,done_,eq⟩ := Option.map_eq_some_iff.mp cert
  obtain ⟨counts,root⟩ := Prod.mk.inj eq
  exact ⟨r,done_,counts,(Readback.graphRoot_spec ..).mpr root⟩

private theorem tally_perm (h : as.Perm bs) : tally as = tally bs := by
  simp only [tally,h.length_eq,h.countP_eq]

private theorem history_tally (tr : Trace (RefFire compareRequests) fs (refInit A source) r) :
    tally (r.past.map Frame.action) = tally (fs.map Frame.action) := by
  simp only [FixedReference.past_of_trace tr,refInit,List.append_nil,List.map_reverse,tally,List.length_reverse,
    List.countP_reverse]

private abbrev sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
abbrev initial (A : Placement) := start implementation A source closed

private theorem physical_witness (inside : HasLAPP A) :
    ∃ cs h, Trace (LiveFire implementation) cs (initial A) h ∧ Terminal (RunStep implementation) h ∧
      tally (cs.filterMap Charge.commit) = expected A ∧
      ∀ v, AmbientCopySpec.physical h.val v ↔ idTerm = v := by
  obtain ⟨r,done_,count,root⟩ := driver A inside
  obtain ⟨⟨_,_,path⟩,halt⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,tr,_⟩ := path.labels
  obtain ⟨cs,h,actual,paid,rel⟩ := sim.replayTrace tr (sim.initial A source closed)
  have stop := sim.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel halt
  exact ⟨cs,h,actual,stop,by rw [paid,← history_tally tr,count],
    fun v => (sim.observe rel stop v).trans (AmbientCopySpec.of_ordinary root)⟩

private theorem underlying {g h : Live implementation} (tr : Trace (LiveFire implementation) cs g h) :
    Trace (Fire implementation.toMachine) cs g.val h.val := by
  induction tr with
  | nil => exact .nil
  | cons step _ ih => exact .cons step ih

/-- All charges of a complete physical schedule include work on the erased
    argument. The physical graph at its endpoint reads exactly I. -/
theorem physical_complete (inside : HasLAPP A) (tr : Trace (LiveFire implementation) cs (initial A) h)
    (halt : Terminal (RunStep implementation) h) :
    tally (cs.filterMap Charge.commit) = expected A ∧ cs.length = (expected A).steps ∧
      Cost.work 0 cs = (expected A).steps ∧ ∀ v, AmbientCopySpec.physical h.val v ↔ idTerm = v := by
  obtain ⟨ds,g,known,stop,counts,reads⟩ := physical_witness inside
  obtain ⟨rfl,perm⟩ := Schedule.LabelDiamond.agrees (PhysicalSquare.labelDiamond implementation) known tr stop halt
  have actual := (tally_perm (perm.filterMap Charge.commit)).symm.trans counts
  have len := congrArg Counts.steps actual
  change (cs.filterMap Charge.commit).length = _ at len
  rw [Refinement.visible_length (B := implementation) (fun e => FrontCopyMachine.commit_visible e) tr] at len
  have cost := zeroManager_trace_cost (implementation.initial A source) (underlying tr)
  exact ⟨actual,len,by simpa only [noManagers] using cost.trans len,reads⟩

theorem native_complete (inside : HasLAPP A) (path : Steps (RefStep compareRequests) k (refInit A source) r)
    (halt : Terminal (RefStep compareRequests) r) :
    tally (r.past.map Frame.action) = expected A ∧ k = (expected A).steps ∧
      ∀ v, AmbientCopySpec.reference.denotes r v ↔ idTerm = v := by
  obtain ⟨fs,tr,length⟩ := path.labels
  obtain ⟨cs,h,actual,paid,rel⟩ := sim.replayTrace tr (sim.initial A source closed)
  have stop := sim.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel halt
  obtain ⟨count,_,_,reads⟩ := physical_complete inside actual stop
  rw [paid] at count
  have len := congrArg Counts.steps count
  change (fs.map Frame.action).length = _ at len
  exact ⟨(history_tally tr).trans count,by simpa [length] using len,
    fun v => (sim.observe rel stop v).symm.trans (reads v)⟩

theorem native_maximal (inside : HasLAPP A) (run : MaximalRun (RefStep compareRequests) (refInit A source) out) :
    ∃ r, out = some ((expected A).steps,r) ∧ tally (r.past.map Frame.action) = expected A ∧
      ∀ v, AmbientCopySpec.reference.denotes r v ↔ idTerm = v := by
  cases run with
  | finite path stop =>
    obtain ⟨counts,len,reads⟩ := native_complete inside path stop
    exact ⟨_,by rw [len],counts,reads⟩
  | infinite forever =>
    obtain ⟨r,done_,_⟩ := driver A inside
    obtain ⟨u,pre⟩ := forever.prefixOfLength 28
    have bound := (NativeDriverBound.finish_iff_bound closed A 27).mp (by simp [done_]) _ _ pre
    omega

theorem physical_maximal (inside : HasLAPP A) (run : MaximalRun (RunStep implementation) (initial A) out) :
    ∃ h, out = some ((expected A).steps,h) ∧
      (∀ {cs}, Trace (LiveFire implementation) cs (initial A) h →
        tally (cs.filterMap Charge.commit) = expected A ∧ Cost.work 0 cs = (expected A).steps) ∧
      ∀ v, AmbientCopySpec.physical h.val v ↔ idTerm = v := by
  obtain ⟨cs,h,tr,stop,_⟩ := physical_witness inside
  obtain ⟨_,len,_,reads⟩ := physical_complete inside tr stop
  refine ⟨h,len ▸ PhysicalSquare.maximal tr.steps stop run,?_,reads⟩
  intro ds other
  obtain ⟨counts,_,work,_⟩ := physical_complete inside other stop
  exact ⟨counts,work⟩

end S8S10.PortOrigin.ErasedOmegaPlacements
