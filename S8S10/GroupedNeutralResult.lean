import S8S10.GroupedSourceAudit
import S8S10.AmbientResultCertificate

namespace S8S10.PortOrigin.GroupedNeutralResult

open FrontCopyFanHistory (compareRequests)
open FrontCopyMachine (implementation)
open Schedule (Trace Steps Terminal MaximalRun)

/-- In the surrounding context h, the argument is λy.h y y y. -/
def argument : Term := .lam (.app (.app (.app (.var 1) (.var 0)) (.var 0)) (.var 0))
private def body : Term := .lam (.app (.app (.var 1) (.var 0)) (.var 0))
def source : Term := .lam (.app body argument)
def value : Term := .lam (.app (.app (.var 0) argument) argument)
abbrev placement : Placement := fun _ => true
abbrev seed := refInit placement source

theorem closed : source.Closed := by
  simp [source,argument,body,Term.Closed,Term.Scoped]

def before := Nat.repeat (ReferenceDriver.tick compareRequests) 15 seed
def finish := ReferenceDriver.finish? compareRequests 30 seed
def endpoint := finish.getD seed
def frames := endpoint.past.reverse

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem earlier :
    DynamicBinderMeeting.locate before 36 11 = none ∧ FrozenFanContact.locate before 36 11 = none ∧
    GeneralIdentityBindings.locate before 36 11 = none ∧ HistoryOracle.LiveFan before 36 11 := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  decide +kernel

private theorem reach_before : ∃ k, Steps (RefStep compareRequests) k seed before := ReferenceDriver.repeat_prefix .. 

attribute [local irreducible] before

/-- Arbitrary search fuel cannot recover a missing producer description. -/
theorem old_incomplete (fuel : Nat) :
    ¬ NativeCoverageTree.Covered (SingleIdentityScheduleAudit.lookup fuel) compareRequests seed := by
  intro cover
  obtain ⟨_,pre⟩ := reach_before
  have hit := cover pre earlier.2.2.2
  obtain ⟨xs,_,old | idHit⟩ := (SingleIdentityScheduleAudit.lookup_iff closed pre).mp hit
  · have dyn := earlier.1
    have frozen := earlier.2.1
    generalize h : compareRequests before 36 11 = bit at old
    cases bit <;> simp [FanBindingSearch.Witness,DynamicBinderMeeting.query,FrozenFanContact.query,dyn,frozen] at old
  · simp only [GeneralIdentityBindings.query,earlier.2.2.1,Option.bind_eq_bind,Option.bind_none] at idHit
    contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked : finish.isSome = true ∧ frames.length = 30 ∧
    (TraceSourceJoin.contacts [] frames).map (fun c => (c.state.past.length,c.answer)) = [(15,false),(16,false)] ∧
    GroupedSourceAudit.check 0 frames = true ∧
    Readback.graphRoot? (graphOf endpoint.net) = none ∧
    (endpoint.net.nodes.filter (fun n => n.2 == .dupPos)).length = 3 ∧
    AmbientResultCertificate.verify endpoint 20 [[.body]] = some value := by decide +kernel

private theorem some_getD {opt : Option α} (d : α) (yes : opt.isSome = true) : opt = some (opt.getD d) := by
  cases opt <;> simp_all

theorem completed : ReferenceDriver.finish? compareRequests 30 seed = some endpoint :=
  some_getD (opt := finish) seed checked.1

attribute [local irreducible] endpoint

theorem native : Trace (RefFire compareRequests) frames seed endpoint := by
  obtain ⟨⟨_,_,reach⟩,_⟩ := ReferenceDriver.sound completed
  obtain ⟨fs,path,_⟩ := reach.labels
  have timeline := FixedReference.past_of_trace path
  simpa only [frames,timeline,seed,refInit,List.append_nil,List.reverse_reverse] using path

theorem stopped : Terminal (RefStep compareRequests) endpoint := (ReferenceDriver.sound completed).2

theorem covered : NativeCoverageTree.Covered (GroupedSourceAudit.lookup 0) compareRequests seed :=
  (GroupedSourceAudit.check_iff closed native stopped).mp checked.2.2.2.1

/-- On this complete execution only the two COMM events need witnesses;
    both are obtained at the input term (zero source-prefix fuel). -/
theorem strict : Trace (GroupedSourceMachine.Fires source) frames seed endpoint ∧
    (TraceSourceJoin.contacts [] frames).map (fun c => (c.state.past.length,c.answer)) = [(15,false),(16,false)] :=
  ⟨(GroupedSourceAudit.trace_iff closed (.nil (s := seed))).mpr ⟨native,0,checked.2.2.2.1⟩,checked.2.2.1⟩

theorem retained : Readback.graphRoot? (graphOf endpoint.net) = none ∧
    (endpoint.net.nodes.filter (fun n => n.2 == .dupPos)).length = 3 ∧
    AmbientResultCertificate.verify endpoint 20 [[.body]] = some value := checked.2.2.2.2

theorem result : AmbientCopySpec.reference.denotes endpoint value ∧ source.NormalFormOf value :=
  ((AmbientResultCertificate.exists_verify_iff closed native.steps).mp ⟨20,[[.body]],retained.2.2⟩).2

/-- Any maximal physical execution delivers the one-beta source normal form.
    The coloured read is essential on this retained terminal. -/
theorem physical (run : MaximalRun (RunStep implementation) (start implementation placement source closed) out) :
    ∃ h, out = some (30,h) ∧ (∀ w, AmbientCopySpec.physical h.val w ↔ source.NormalFormOf w) ∧
      ∀ {cs}, Trace (LiveFire implementation) cs (start implementation placement source closed) h →
        Cost.work (managerCount (implementation.initial placement source)) cs = 30 := by
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨cs,h,path,paid,rel⟩ := sim.replayTrace native (sim.initial placement source closed)
  have halt := sim.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel stopped
  have len : cs.length = 30 := by
    rw [← Refinement.visible_length (B := implementation) (fun e => FrontCopyMachine.commit_visible e) path,paid]
    simpa using checked.2.1
  have reads := (sim.observe rel halt value).2 result.1
  refine ⟨h,len ▸ PhysicalSquare.maximal path.steps halt run,fun w => ?_,?_⟩
  · constructor
    · intro actual; exact AmbientCopySpec.unique reads actual ▸ result.2
    · intro normal; exact result.2.unique normal ▸ reads
  · intro ds actual
    exact (FrontCopyFanRefinement.work_eq_reference closed native.steps stopped actual halt).trans checked.2.1

end S8S10.PortOrigin.GroupedNeutralResult
