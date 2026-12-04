import S8S10.GroupedNeutralResult
import S8S10.IdentityPhysicalOutcomes

namespace S8S10.PortOrigin.GroupedNeutralIdentitySpine

open GroupedNeutralResult (source placement value frames closed)
open FrontCopyMachine (machine implementation)
open IdentitySpineComposition (operandPlacement rotations)
open IdentitySpineDriver (spine)
open IdentityPhysicalSpine (compiled address)
open Schedule (Trace Terminal MaximalRun)
open FrontCopySilentPrefix (Finishes word fan)

attribute [local irreducible] GroupedNeutralResult.endpoint GroupedNeutralResult.frames

/-- λh.(λx.h x x) (λy.h y y y), with all its own applications eager. -/
theorem driver : SourceTableDriverCriterion.DriverSound placement source := by
  apply (PhysicalDriverOutcome.driver_iff closed).mpr
  intro cs h tr halt
  obtain ⟨u,eq,actual⟩ := GroupedChurchCounterexample.lift_trace (B := implementation)
    tr (start _ placement source closed) rfl
  have stop : Terminal (RunStep implementation) u := by
    rintro v ⟨c,edge⟩
    apply halt v.val ⟨c,?_⟩
    rw [← eq]
    exact edge
  obtain ⟨w,done_,seen,_⟩ := GroupedNeutralResult.physical (.finite actual.steps stop)
  obtain rfl := (Prod.mk.inj (Option.some.inj done_)).2
  exact ⟨value,eq ▸ ((seen value).mpr GroupedNeutralResult.result.2),GroupedNeutralResult.result.2⟩

private theorem answers : frames.filterMap (fun f => f.action.pairing) = [false,false] := by
  have project (past fs : List Frame) :
      (TraceSourceJoin.contacts past fs).map (fun c => c.answer) = fs.filterMap (fun f => f.action.pairing) := by
    induction fs generalizing past with
    | nil => rfl
    | cons f fs ih => cases h : f.action.pairing <;> simp [TraceSourceJoin.contacts,h,ih]
  have eq := congrArg (List.map Prod.snd) GroupedNeutralResult.strict.2
  simpa only [List.map_map,Function.comp_def,project,List.map_cons,List.map_nil] using eq

private theorem base :
    ∃ h, Finishes (compiled placement source) h 30 [false,false] ∧ AmbientCopySpec.physical h value := by
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨cs,h,path,paid,rel⟩ := sim.replayTrace GroupedNeutralResult.native (sim.initial placement source closed)
  have halt := sim.coupled_halt FrontCopyMachine.commit_visible rel GroupedNeutralResult.stopped
  have rawStop : Terminal (PhysStep machine) h.val := by
    rintro z ⟨c,step⟩
    obtain ⟨u,_,edge⟩ := live_admits (s := h) step
    exact halt u ⟨c,edge⟩
  obtain ⟨w,endEq,_,cost⟩ := GroupedNeutralResult.physical (.finite path.steps halt)
  obtain rfl := (Prod.mk.inj (Option.some.inj endEq)).2
  have rawWord := congrArg (List.filterMap Action.pairing) paid
  simp only [List.filterMap_filterMap,List.filterMap_map,Function.comp_def,answers] at rawWord
  exact ⟨h.val,⟨cs,PhysicalDriverOutcome.forget path,rawStop,by simpa [noManagers] using cost path,rawWord⟩,
    (sim.observe rel halt value).2 GroupedNeutralResult.result.1⟩

theorem driver_wrapped (k : Nat) (A : Placement) (atOperand : operandPlacement k A = placement) :
    SourceTableDriverCriterion.DriverSound A (spine k source) :=
  (IdentityPhysicalOutcomes.driver_iff k A closed).mpr (atOperand ▸ driver)

theorem finishes (k : Nat) (A : Placement) (atOperand : operandPlacement k A = placement) :
    ∃ h, Finishes (compiled A (spine k source)) h (30+k+rotations k A) [false,false] ∧
      AmbientCopySpec.physical h value ∧ (spine k source).NormalFormOf value := by
  obtain ⟨g,baseRun,obs⟩ := base
  apply Exists.intro (FrontCopyAddressReplay.image (address k) g)
  refine ⟨(IdentityPhysicalOutcomes.finishes k A closed).mpr ⟨g,30,rfl,by omega,atOperand ▸ baseRun⟩,
    (AmbientAddressRead.physical (IdentityPhysicalSpine.address_inj k) g value).mpr obs,
    (IdentitySpineComposition.source_nf k).mpr GroupedNeutralResult.result.2⟩

/-- Every maximal physical schedule halts at the same graph. Every trace
    reaching this endpoint pays all wrapper steps and performs exactly
    the two COMM interactions, even if it starts inside the operand. -/
theorem all_schedules (k : Nat) (A : Placement) (atOperand : operandPlacement k A = placement) :
    let s := start implementation A (spine k source) (IdentitySpineDriver.closed closed k)
    let n := 30+k+rotations k A
    ∃ u, (∀ out, MaximalRun (RunStep implementation) s out → out = some (n,u)) ∧
      (∀ v, AmbientCopySpec.physical u.val v ↔ (spine k source).NormalFormOf v) ∧
      ∀ {cs}, Trace (LiveFire implementation) cs s u → Cost.work 0 cs = n ∧ word cs = [false,false] := by
  dsimp only
  obtain ⟨g,⟨xs,path,stop,cost,bits⟩,obs,normal⟩ := finishes k A atOperand
  obtain ⟨u,eq,physical⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) path
    (start implementation A _ (IdentitySpineDriver.closed closed k)) rfl
  have stopU : Terminal (RunStep implementation) u := by
    rintro z ⟨c,e⟩
    apply stop z.val ⟨c,?_⟩
    rw [← eq]
    exact e
  have len := (FrontCopyMachine.no_managers.work_eq_length physical).symm.trans cost
  refine ⟨u,fun out run => len ▸ PhysicalSquare.maximal physical.steps stopU run,?_,?_⟩
  · intro v
    rw [eq]
    exact ⟨fun actual => AmbientCopySpec.unique obs actual ▸ normal,fun nf => normal.unique nf ▸ obs⟩
  · intro cs tr
    obtain ⟨_,perm⟩ := Schedule.LabelDiamond.agrees (PhysicalSquare.labelDiamond implementation) tr physical stopU stopU
    refine ⟨(FrontCopyMachine.no_managers.work_eq_length tr).trans (perm.length_eq.trans len),?_⟩
    apply (List.perm_replicate (n := 2) (a := false)).mp
    have p : (word cs).Perm (word xs) := perm.filterMap fan
    rw [bits] at p
    exact p

end S8S10.PortOrigin.GroupedNeutralIdentitySpine
