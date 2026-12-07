import S8S10.NativeRetainedFanNamesCore

/-! Actual retained keys on the two fronts born by native lambda copying. -/
namespace S8S10.PortOrigin.NativeLamCopyKeys

open TotalProducerHistory (Tree extract rhs)
open CompiledSiteNames (Name)
open CompleteMeetingKeys (vertex)
open NativeRetainedFanNames (record key labelKey)
open LampingReadbackConstruction (ForkKey fork)

private theorem after_fire (edge : RefFire o r f u) :
    vertex t u = extract (CompiledSiteNames.seed (SourcePlacementRecovery.placement r) t)
      r.initialNet (f :: r.past) := by
  have log : u.past = f :: r.past := by cases edge; rfl
  simp only [vertex,SourcePlacementRecovery.placement,edge.initialNet_eq,log]

private def patch : Net Tag := (nativeRhs false .lam .dupNeg).getD default

private theorem patch_eq : rhs (actionOf .lam .dupNeg false) = some patch := rfl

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

/-- The retained records use the two actual consumed producer trees and the
    native slots: binder front 2 and body front 3. -/
theorem front_records (edge : RefFire o r f u)
    (act : f.action = actionOf .lam .dupNeg false)
    (left : record r f.positiveId .lam = some p)
    (right : record r f.negativeId .dupNeg = some n) :
    record u (f.before.nextId + 2) .dupPos = some (.output f.action 2 p n) ∧
    record u (f.before.nextId + 3) .dupNeg = some (.output f.action 3 p n) := by
  have lam : f.action.positive = .lam := congrArg Action.positive act
  have dup : f.action.negative = .dupNeg := congrArg Action.negative act
  have rule : rhs f.action = some patch := act ▸ patch_eq
  constructor
  · exact newborn_record edge (lam ▸ left) (dup ▸ right) rule (by decide)
  · exact newborn_record edge (lam ▸ left) (dup ▸ right) rule (by decide)

/-- Lambda copying preserves the consumed request's real decoded key on
    both new fronts. The old key may be absent; no arbitrary key assignment
    or successful readback is assumed. -/
theorem front_keys (edge : RefFire o r f u)
    (act : f.action = actionOf .lam .dupNeg false)
    (left : record r f.positiveId .lam = some p)
    (right : record r f.negativeId .dupNeg = some n) :
    labelKey u (f.before.nextId + 2) .dupPos = labelKey r f.negativeId .dupNeg ∧
    labelKey u (f.before.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg := by
  obtain ⟨binder,body⟩ := front_records edge act left right
  simp only [labelKey,LampingReadbackConstruction.nativeFan,key,binder,body,right]
  simp [fork,act,actionOf,Option.map_map,Function.comp_def]

/-- When the actual consumed fan decodes, both new fronts decode to that
    very key; the premise queries the retained decoder, not a test labeling. -/
theorem front_keys_some (edge : RefFire o r f u)
    (act : f.action = actionOf .lam .dupNeg false)
    (left : record r f.positiveId .lam = some p)
    (right : record r f.negativeId .dupNeg = some n)
    (decoded : labelKey r f.negativeId .dupNeg = some k) :
    labelKey u (f.before.nextId + 2) .dupPos = some k ∧
    labelKey u (f.before.nextId + 3) .dupNeg = some k := by
  simpa only [decoded] using front_keys edge act left right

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

/-- Every closed compiled native prefix supplies both producer records.
    Thus the real front-key equalities need no naming assumption on a
    reachable lambda-copy step, for any native oracle. -/
theorem front_keys_of_steps (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u)
    (act : f.action = actionOf .lam .dupNeg false) :
    labelKey u (f.before.nextId + 2) .dupPos = labelKey r f.negativeId .dupNeg ∧
    labelKey u (f.before.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg := by
  have lam : f.action.positive = .lam := congrArg Action.positive act
  have dup : f.action.negative = .dupNeg := congrArg Action.negative act
  have live : (f.positiveId,.lam) ∈ r.net.nodes ∧ (f.negativeId,.dupNeg) ∈ r.net.nodes := by
    cases edge with
    | fire active rule =>
      exact ⟨lam ▸ active.2.1,dup ▸ active.2.2.1⟩
  obtain ⟨p,left⟩ := resident_record closed pre live.1
  obtain ⟨n,right⟩ := resident_record closed pre live.2
  exact front_keys edge act left right

/-- A successful actual old key is carried by both fronts on a reachable
    copy, without separate producer-record premises. -/
theorem front_keys_of_steps_some (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u)
    (act : f.action = actionOf .lam .dupNeg false)
    (decoded : labelKey r f.negativeId .dupNeg = some name) :
    labelKey u (f.before.nextId + 2) .dupPos = some name ∧
    labelKey u (f.before.nextId + 3) .dupNeg = some name := by
  simpa only [decoded] using front_keys_of_steps closed pre edge act

end S8S10.PortOrigin.NativeLamCopyKeys
