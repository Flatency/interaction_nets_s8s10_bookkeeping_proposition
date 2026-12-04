import S8S10.NativeKeyedFanControl

/-! Both remaining fan-consuming unary controls use the same actual
skeleton and finite keyed-read transport as NFRC+ / DUP-. -/
namespace S8S10.PortOrigin.NativeKeyedPositiveFanControl
open NativeKeyedFanControl (Recorded compiled_recorded record_output shape_root_equiv)
open NativeRetainedFanNames (record labelKey)
open NativeBalancedFanRead (rawRead)
open DemandSkeletonCuts (residual)

/-- The two negative unary controls in the actual native table. -/
def demand (normal : Bool) : Tag := if normal then .nfrcNeg else .frc

/-- Exact local ports, shared by the two controls. Old fan auxiliaries
are pins 0/1; the old control auxiliary is pin 2. -/
theorem patch (normal bit : Bool) :
    nativeRhs bit .dupPos (demand normal) = some
      ⟨[(0,demand normal),(1,demand normal),(2,.dupPos)],
       [(.pin 0,.port 0 0),(.pin 1,.port 1 0),(.pin 2,.port 2 0),
        (.port 0 1,.port 2 1),(.port 1 1,.port 2 2)]⟩ := by
  cases normal <;> cases bit <;> rfl

/-- A single moving positive fan keeps its interpreted key at the actual
new front (slot 2), though its producer tree and front flag change. -/
theorem dup_key (edge : RefFire o r f s)
    (rule : f.action.positive = .dupPos ∧ f.action.negative = demand normal)
    (records : Recorded r) :
    labelKey s (f.before.nextId + 2) .dupPos = labelKey r f.positiveId .dupPos := by
  cases edge with
  | @fire i j a b rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    cases normal <;> cases selected
    all_goals
      obtain ⟨p,hp⟩ := records live.2.1
      obtain ⟨n,hn⟩ := records live.2.2.1
      have out := record_output (o := o) (RefFire.fire live rfl) hp hn
        (slot := 2) (tag := .dupPos) rfl rfl
      simp only [labelKey,NativeRetainedFanNames.key,LampingReadbackConstruction.nativeFan] at *
      simp only [beq_self_eq_true,Bool.true_or,ite_true,out,Option.bind_some]
      simp only [frameOf,hp,Option.bind_some]
      change ((LampingReadbackConstruction.fork p).map (fun v => (v.1,true))).map Prod.fst =
        (LampingReadbackConstruction.fork p).map Prod.fst
      cases LampingReadbackConstruction.fork p <;> rfl

private theorem front_name (normal : Bool) :
    DemandSkeletonCuts.names [frameOf o r i j .dupPos (demand normal)] (r.net.nextId+2) = i := by
  have high : ¬ r.net.nextId+2 < r.net.nextId := by omega
  simp only [DemandSkeletonCuts.names,frameOf,residual,if_neg high,Nat.add_sub_cancel_left]
  cases normal <;> rfl

/-- Complete finite-root equivalence for either actual DUP+ / FRC or
DUP+ / NFRC- installation. The stack may be arbitrary, including empty at
this fan's key. Both successful and unsuccessful key decoding are handled. -/
theorem dup_equiv (wf : r.net.WellFormed nativeSignature [.neg])
    (step : RefFire o r f s)
    (rule : f.action.positive = .dupPos ∧ f.action.negative = demand normal)
    (records : Recorded r) :
    (∃ fuel, rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead s.net (labelKey s) fuel [] ctx (.pin 0) = some t) := by
  apply shape_root_equiv wf step
  · rw [rule.1,rule.2]; cases normal <;> rfl
  have bornKey := dup_key step rule records
  have retained := NativeRetainedFanNames.retained_labelKeys step
  cases step with
  | @fire i j a b rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    cases normal <;> cases selected
    all_goals
      intro n tag new fan
      rcases FanExchangeGraph.contract_member.mp new with ⟨old,ni,nj⟩ | ⟨slot,mem,rfl⟩
      · have name (b : Tag) : DemandSkeletonCuts.names [frameOf o r i j .dupPos b] n = n := by
          simp [DemandSkeletonCuts.names,residual,frameOf,r.net.lt_nextId_of_mem old]
        rw [name]
        exact (retained n tag old ni nj).symm
      · first
          | change (slot,tag) ∈ [(0,Tag.frc),(1,Tag.frc),(2,Tag.dupPos)] at mem
          | change (slot,tag) ∈ [(0,Tag.nfrcNeg),(1,Tag.nfrcNeg),(2,Tag.dupPos)] at mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rcases fan with h|h <;> cases h
        · rcases fan with h|h <;> cases h
        · rw [front_name]
          exact bornKey

/-- Arbitrary actual compiled prefixes discharge producer completeness and
well-formedness. Neither ordinary readability nor a target read is needed. -/
theorem compiled_dup (closed : source.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A source) r)
    (step : RefFire o r f s)
    (rule : f.action.positive = .dupPos ∧ f.action.negative = demand normal) :
    (∃ fuel, rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead s.net (labelKey s) fuel [] ctx (.pin 0) = some t) :=
  dup_equiv (reference_compiled_wellFormed closed pre) step rule (compiled_recorded closed pre)

/-- All three fan-consuming controls from the exact shape classification
now have the same unconditional compiled-prefix endpoint interface. -/
theorem compiled_remaining (closed : source.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A source) r)
    (step : RefFire o r f s)
    (shape : AffineAdminPatch.shapePreserving f.action.positive f.action.negative = true)
    (nonadmin : AffineAdminPatch.administrative f.action.positive f.action.negative = false)
    (fan : f.action.positive = .dupPos ∨ f.action.negative = .dupNeg) :
    (∃ fuel, rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead s.net (labelKey s) fuel [] ctx (.pin 0) = some t) := by
  rcases (NativeKeyedFanControl.remaining_fan_controls _ _).mp ⟨shape,nonadmin,fan⟩ with h|h|h
  · exact NativeKeyedFanControl.compiled_nfrc_dup closed pre step h
  · exact compiled_dup (normal := false) closed pre step h
  · exact compiled_dup (normal := true) closed pre step h

end S8S10.PortOrigin.NativeKeyedPositiveFanControl
