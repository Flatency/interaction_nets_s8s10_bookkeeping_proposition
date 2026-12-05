import S8S10.NativeKeyedAdmin

/-! A moving fan crossing a unary control is reallocated, not retained.
Its actual complete producer record changes but its interpreted key does not. -/
namespace S8S10.PortOrigin.NativeKeyedFanControl
open NativeRetainedFanNames (record labelKey)
open NativeBalancedFanRead (rawRead)
open TotalProducerHistory (Tree extract)
open CompiledSiteNames (Name)
open DemandSkeletonInventory (Visible Named Same)
open DemandSkeletonTransport (byName)
open DemandSkeletonCuts (residual)

/-- Exact remaining shape-preserving fan cases in the real native table.
LAPP/DUP- is outside this class because it copies syntax. -/
theorem remaining_fan_controls (a b : Tag) :
    (AffineAdminPatch.shapePreserving a b = true ∧
      AffineAdminPatch.administrative a b = false ∧ (a = .dupPos ∨ b = .dupNeg)) ↔
    (a = .nfrcPos ∧ b = .dupNeg) ∨
      (a = .dupPos ∧ b = .frc) ∨ (a = .dupPos ∧ b = .nfrcNeg) := by
  cases a <;> cases b <;> decide

/-- Complete producer records, rather than successful fan-key decoding.
This includes administrative parents with no fan interpretation. -/
def Recorded (r : RefState) : Prop :=
  ∀ {n tag}, (n,tag) ∈ r.net.nodes → ∃ tree, record r n tag = some tree

/-- Every actual compiled prefix supplies this condition; no scheduling
policy, ordinary read, or keyed read is required. -/
theorem compiled_recorded (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r) : Recorded r := by
  intro n tag live
  have seed : TotalProducerHistory.Total r.initialNet
      (CompiledSiteNames.seed (SourcePlacementRecovery.placement r) t) := by
    intro id tag mem
    exact CompiledSiteNames.seed_total (SourcePlacementRecovery.compile_recovered closed pre ▸ mem)
  have start : Schedule.Steps (RefStep o) k ⟨r.initialNet,[]⟩ r := by
    rw [RefState.initialNet_of_steps pre]
    exact pre
  obtain ⟨tree,hit⟩ := TotalProducerHistory.total seed start live
  exact ⟨tree,by simpa [record,RefState.source_of_steps closed pre,CompleteMeetingKeys.vertex] using hit⟩

/-- The real newborn producer record at a declared output slot. -/
theorem record_output (edge : RefFire o r f s)
    (left : record r f.positiveId f.action.positive = some p)
    (right : record r f.negativeId f.action.negative = some n)
    (patch : TotalProducerHistory.rhs f.action = some net)
    (decl : net.nodes.lookup slot = some tag) :
    record s (f.before.nextId + slot) tag = some (.output f.action slot p n) := by
  have src : s.source? = r.source? := congrArg (fun g => Readback.graphInput? (graphOf g)) edge.initialNet_eq
  have past : s.past = f :: r.past := by cases edge; rfl
  have fresh : ¬ f.before.nextId + slot < f.before.nextId := by omega
  unfold record at left right ⊢
  cases input : r.source? with
  | none => simp [input] at left
  | some term =>
    simp only [input,Option.bind_some] at left right
    simp only [src,input,Option.bind_some,CompleteMeetingKeys.vertex,
      SourcePlacementRecovery.placement,edge.initialNet_eq,past]
    unfold CompleteMeetingKeys.vertex SourcePlacementRecovery.placement at left right
    simp [extract,fresh,patch,decl,guard,left,right]

private theorem chosen (unique : Named g name) (live : Visible g n tag) :
    byName g name (name n) = n := by
  classical
  have exists_ : ∃ m, (∃ t, Visible g m t) ∧ name m = name n := ⟨n,⟨tag,live⟩,rfl⟩
  rw [byName,dif_pos exists_]
  obtain ⟨t,ht⟩ := exists_.choose_spec.1
  exact unique ht live exists_.choose_spec.2

private theorem fan_visible (node : (n,tag) ∈ g.nodes) (fan : tag = .dupPos ∨ tag = .dupNeg) : Visible g n tag := by
  rcases fan with rfl|rfl <;> exact ⟨_,node,rfl,rfl⟩

/-- Exact producer-key law for NFRC+ crossing DUP-. Both parent records
exist, but the moving fan's key is allowed to be none. -/
theorem nfrc_dup_key (edge : RefFire o r f s)
    (rule : f.action.positive = .nfrcPos ∧ f.action.negative = .dupNeg)
    (records : Recorded r) :
    labelKey s (f.before.nextId + 2) .dupNeg = labelKey r f.negativeId .dupNeg := by
  cases edge with
  | @fire i j a b rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    cases selected
    obtain ⟨p,hp⟩ := records live.2.1
    obtain ⟨n,hn⟩ := records live.2.2.1
    have out := record_output (o := o) (RefFire.fire live rfl) hp hn
      (net := (nativeRhs false .nfrcPos .dupNeg).getD default) (slot := 2) (tag := .dupNeg) rfl rfl
    simp only [labelKey,NativeRetainedFanNames.key,LampingReadbackConstruction.nativeFan] at *
    simp only [beq_self_eq_true,Bool.or_true,ite_true,out,Option.bind_some]
    simp only [frameOf,hn,Option.bind_some]
    change ((LampingReadbackConstruction.fork n).map (fun v => (v.1,true))).map Prod.fst =
      (LampingReadbackConstruction.fork n).map Prod.fst
    cases LampingReadbackConstruction.fork n <;> rfl

private theorem visible_fan (v : Visible g n tag) (fan : tag = .dupPos ∨ tag = .dupNeg) :
    (n,tag) ∈ g.nodes := by
  obtain ⟨a,mem,_,same⟩ := v
  rcases fan with rfl|rfl <;> cases a <;> cases same <;> exact mem

/-- Generic geometry-to-reader adapter. Keys are compared at the actual
syntax predecessor, not at the consumed physical ID. Uses the shared
finite read-tree proof in both directions. -/
theorem shape_root_equiv (wf : r.net.WellFormed nativeSignature [.neg])
    (step : RefFire o r f s)
    (shape : AffineAdminPatch.shapePreserving f.action.positive f.action.negative = true)
    (keys : ∀ n tag, (n,tag) ∈ s.net.nodes → (tag = .dupPos ∨ tag = .dupNeg) →
      labelKey s n tag = labelKey r (DemandSkeletonCuts.names [f] n) tag) :
    (∃ fuel, rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead s.net (labelKey s) fuel [] ctx (.pin 0) = some t) := by
  have wf' := step.wellFormed wf
  cases step with
  | @fire i j a b rhs live rule =>
    let post := contract nativeSignature r.net i j a b rhs
    let name := residual r.net.nextId i j a rhs id
    have names : DemandSkeletonCuts.names [frameOf o r i j a b] = name := by
      change residual r.net.nextId i j a
        ((nativeRhs ((actionOf a b (o r i j)).pairing.getD false) a b).getD default) id = name
      rw [Lineage.actual_patch,rule]
      rfl
    rw [names] at keys
    have inv : Same r.net id post name :=
      DemandSkeletonInventory.step wf live shape rule id (fun _ _ eq => eq)
    have cuts := DemandSkeletonCuts.step wf live shape rule id
    have sim := DemandSkeletonTransport.simulation wf wf' inv cuts
    have backInv : Same post name r.net id := ⟨inv.right,inv.left,fun k t => (inv.occurs k t).symm⟩
    have back := DemandSkeletonTransport.simulation wf' wf backInv (fun vis => (cuts vis).symm)
    have forwardKeys : NativeKeyedSkeletonTransport.FanKeys r.net (fun n => byName post name n)
        (labelKey r) (labelKey ⟨post,frameOf o r i j a b :: r.past⟩) := by
      intro n tag old fan
      obtain ⟨m,hm,eq,_⟩ := inv.forward (fan_visible old fan)
      change name m = n at eq
      have found : byName post name n = m := by
        rw [← eq]
        exact chosen inv.right hm
      simpa only [found,eq] using (keys m tag (visible_fan hm fan) fan).symm
    have backwardKeys : NativeKeyedSkeletonTransport.FanKeys post (fun n => byName r.net id (name n))
        (labelKey ⟨post,frameOf o r i j a b :: r.past⟩) (labelKey r) := by
      intro n tag new fan
      obtain ⟨m,hm,eq,_⟩ := inv.backward (fan_visible new fan)
      change m = name n at eq
      have found : byName r.net id (name n) = name n := by
        rw [← eq]
        exact chosen (fun _ _ eq => eq) hm
      simpa only [found] using keys n tag new fan
    constructor
    · rintro ⟨fuel,read⟩
      exact NativeKeyedSkeletonTransport.root_transport (.of_wellFormed wf) (.of_wellFormed wf') sim forwardKeys read
    · rintro ⟨fuel,read⟩
      exact NativeKeyedSkeletonTransport.root_transport (.of_wellFormed wf') (.of_wellFormed wf) back backwardKeys read

/-- Actual NFRC+ / DUP- propagation preserves every finite root read,
for every incoming stack. No old or new ordinary read is assumed. -/
theorem nfrc_dup_equiv (wf : r.net.WellFormed nativeSignature [.neg])
    (step : RefFire o r f s)
    (rule : f.action.positive = .nfrcPos ∧ f.action.negative = .dupNeg)
    (records : Recorded r) :
    (∃ fuel, rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead s.net (labelKey s) fuel [] ctx (.pin 0) = some t) := by
  apply shape_root_equiv wf step
  · rw [rule.1,rule.2]; rfl
  have bornKey := nfrc_dup_key step rule records
  have retained := NativeRetainedFanNames.retained_labelKeys step
  cases step with
  | @fire i j a b rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    cases selected
    intro n tag new fan
    rcases FanExchangeGraph.contract_member.mp new with ⟨old,ni,nj⟩ | ⟨slot,mem,rfl⟩
    · have name : DemandSkeletonCuts.names [frameOf o r i j .nfrcPos .dupNeg] n = n := by
        simp [DemandSkeletonCuts.names,residual,frameOf,r.net.lt_nextId_of_mem old]
      rw [name]
      exact (retained n tag old ni nj).symm
    · change (slot,tag) ∈ [(0,Tag.nfrcPos),(1,Tag.nfrcPos),(2,Tag.dupNeg)] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rcases fan with h|h <;> cases h
      · rcases fan with h|h <;> cases h
      · have name : DemandSkeletonCuts.names [frameOf o r i j .nfrcPos .dupNeg] (r.net.nextId+2) = j := by
          have high : ¬ r.net.nextId+2 < r.net.nextId := by omega
          simp [DemandSkeletonCuts.names,residual,frameOf,actionOf,nativeRhs,high,
            DemandSkeletonCuts.parent,DemandSkeletonCuts.ordinal,AffineAdminPatch.kept,AffineAdminPatch.unary]
        rw [name]
        exact bornKey

/-- Compiled reachability removes the producer-record premise completely. -/
theorem compiled_nfrc_dup (closed : source.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A source) r)
    (step : RefFire o r f s)
    (rule : f.action.positive = .nfrcPos ∧ f.action.negative = .dupNeg) :
    (∃ fuel, rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead s.net (labelKey s) fuel [] ctx (.pin 0) = some t) :=
  nfrc_dup_equiv (reference_compiled_wellFormed closed pre) step rule (compiled_recorded closed pre)

end S8S10.PortOrigin.NativeKeyedFanControl
