import S8S10.NativeRetainedFanKeyStability

/-! Actual producer keys on APP-copy fronts and their preservation through
    any later finite sequence of firings that does not consume the node. -/
namespace S8S10.PortOrigin.NativeAppCopyKeys

open TotalProducerHistory (extract rhs)
open CompleteMeetingKeys (vertex)
open NativeRetainedFanNames (record key labelKey)
open LampingReadbackConstruction (fork)

private theorem after_fire (edge : RefFire o r f u) :
    vertex t u = extract (CompiledSiteNames.seed (SourcePlacementRecovery.placement r) t)
      r.initialNet (f :: r.past) := by
  have log : u.past = f :: r.past := by cases edge; rfl
  simp only [vertex,SourcePlacementRecovery.placement,edge.initialNet_eq,log]

private def patch : Net Tag := (nativeRhs false .dupPos .app).getD default

private theorem patch_eq : rhs (actionOf .dupPos .app false) = some patch := rfl

private theorem newborn_record (edge : RefFire o r f u)
    (left : record r f.positiveId f.action.positive = some p)
    (right : record r f.negativeId f.action.negative = some n)
    (rule : rhs f.action = some net) (decl : net.nodes.lookup slot = some tag) :
    record u (f.before.nextId + slot) tag = some (.output f.action slot p n) := by
  obtain ⟨t,src,left⟩ := Option.bind_eq_some_iff.mp left
  have same : u.source? = r.source? := congrArg (fun g => Readback.graphInput? (graphOf g)) edge.initialNet_eq
  simp only [record,src,Option.bind_some] at right
  simp only [record,same,src,Option.bind_some]
  rw [after_fire edge]
  unfold vertex at left right
  have fresh : ¬ f.before.nextId + slot < f.before.nextId := by omega
  simp [extract,fresh,rule,decl,guard,left,right]

/-- Both APP fronts use the two actual consumed producer trees and their
    actual native output slots: negative front 2 and positive front 3. -/
theorem front_records (edge : RefFire o r f u)
    (act : f.action = actionOf .dupPos .app false)
    (left : record r f.positiveId .dupPos = some p)
    (right : record r f.negativeId .app = some n) :
    record u (f.before.nextId + 2) .dupNeg = some (.output f.action 2 p n) ∧
    record u (f.before.nextId + 3) .dupPos = some (.output f.action 3 p n) := by
  have positive : f.action.positive = .dupPos := congrArg Action.positive act
  have negative : f.action.negative = .app := congrArg Action.negative act
  have rule : rhs f.action = some patch := act ▸ patch_eq
  constructor
  · exact newborn_record edge (positive ▸ left) (negative ▸ right) rule (by decide)
  · exact newborn_record edge (positive ▸ left) (negative ▸ right) rule (by decide)

/-- Both newborn front annotations inherit the moving positive fan's real
    interpreted key. Equality includes the absent-key case and assumes no
    public report, assigned test key or successful source readback. -/
theorem front_keys (edge : RefFire o r f u)
    (act : f.action = actionOf .dupPos .app false)
    (left : record r f.positiveId .dupPos = some p)
    (right : record r f.negativeId .app = some n) :
    labelKey u (f.before.nextId + 2) .dupNeg = labelKey r f.positiveId .dupPos ∧
    labelKey u (f.before.nextId + 3) .dupPos = labelKey r f.positiveId .dupPos := by
  obtain ⟨negative,positive⟩ := front_records edge act left right
  simp only [labelKey,LampingReadbackConstruction.nativeFan,key,negative,positive,left]
  simp [fork,act,actionOf,Option.map_map,Function.comp_def]

private theorem resident_record (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (live : (i,a) ∈ r.net.nodes) : ∃ tree, record r i a = some tree := by
  have seed : TotalProducerHistory.Total r.initialNet
      (CompiledSiteNames.seed (SourcePlacementRecovery.placement r) t) := by
    intro id tag mem
    exact CompiledSiteNames.seed_total (SourcePlacementRecovery.compile_recovered closed pre ▸ mem)
  have fromStart : Schedule.Steps (RefStep o) k ⟨r.initialNet,[]⟩ r := by
    rw [RefState.initialNet_of_steps pre]
    exact pre
  obtain ⟨tree,hit⟩ := TotalProducerHistory.total seed fromStart live
  exact ⟨tree,by simpa [record,RefState.source_of_steps closed pre,vertex] using hit⟩

/-- Any closed compiled prefix supplies the actual parent records, so
    reachable APP copying needs no extra producer-naming hypothesis. -/
theorem front_keys_of_steps (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = actionOf .dupPos .app false) :
    labelKey u (f.before.nextId + 2) .dupNeg = labelKey r f.positiveId .dupPos ∧
    labelKey u (f.before.nextId + 3) .dupPos = labelKey r f.positiveId .dupPos := by
  have positive : f.action.positive = .dupPos := congrArg Action.positive act
  have negative : f.action.negative = .app := congrArg Action.negative act
  have live : (f.positiveId,.dupPos) ∈ r.net.nodes ∧ (f.negativeId,.app) ∈ r.net.nodes := by
    cases edge with
    | fire active rule => exact ⟨positive ▸ active.2.1,negative ▸ active.2.2.1⟩
  obtain ⟨p,left⟩ := resident_record closed pre live.1
  obtain ⟨n,right⟩ := resident_record closed pre live.2
  exact front_keys edge act left right

end S8S10.PortOrigin.NativeAppCopyKeys

namespace S8S10.PortOrigin.NativeRetainedFanNames

/-- A finite actual firing history preserves both residency and the exact
    public producer record when neither principal ever consumes this node.
    The intermediate residency obligations are derived, not assumed. -/
theorem survives_trace (trace : Schedule.Trace (RefFire o) fs r s)
    (live : (n,tag) ∈ r.net.nodes)
    (away : ∀ f ∈ fs, n ≠ f.positiveId ∧ n ≠ f.negativeId) :
    (n,tag) ∈ s.net.nodes ∧ record s n tag = record r n tag := by
  induction trace with
  | nil => exact ⟨live,rfl⟩
  | @cons start f mid fs out edge tail ih =>
    obtain ⟨hp,hn⟩ := away f (by simp)
    have same := NativeResidualBetaGarbage.record_survives edge live hp hn
    have kept : (n,tag) ∈ mid.net.nodes := by
      cases edge
      exact contract_retains_node live hp hn
    obtain ⟨resident,later⟩ := ih kept (fun e he => away e (.tail _ he))
    exact ⟨resident,later.trans same⟩

/-- The actual public key, including `none`, survives every such finite
    continuation. No reachability, well-formedness or oracle agreement is
    added to the existing one-step survivor theorem. -/
theorem labelKey_survives_trace (trace : Schedule.Trace (RefFire o) fs r s)
    (live : (n,tag) ∈ r.net.nodes)
    (away : ∀ f ∈ fs, n ≠ f.positiveId ∧ n ≠ f.negativeId) :
    labelKey s n tag = labelKey r n tag := by
  simp only [labelKey,key,(survives_trace trace live away).2]

end S8S10.PortOrigin.NativeRetainedFanNames
