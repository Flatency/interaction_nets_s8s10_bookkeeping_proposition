import S8S10.NativeRetainedFanNamesCore

/-! Real producer-key stability at surviving native residents.
The existing record theorem is moved verbatim from NativeResidualBetaGarbage
so its clients need not import the whole public-readback research chain. -/
namespace S8S10.PortOrigin.NativeResidualBetaGarbage
open NativeRetainedFanNames (record)

/-- Extending the actual history by a native firing leaves each surviving
    node's full producer tree unchanged. -/
theorem record_survives (fire : RefFire o r f s) (node : (n,a) ∈ r.net.nodes)
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId) : record s n a = record r n a := by
  have src : s.source? = r.source? := congrArg (fun g => Readback.graphInput? (graphOf g)) fire.initialNet_eq
  have past : s.past = f :: r.past := by cases fire; rfl
  have first : f.before = r.net := by cases fire; rfl
  have bound := r.net.lt_nextId_of_mem node
  simp [record,src,CompleteMeetingKeys.vertex,SourcePlacementRecovery.placement,fire.initialNet_eq,
    past,TotalProducerHistory.extract,first,bound,hp,hn,guard]

end S8S10.PortOrigin.NativeResidualBetaGarbage

namespace S8S10.PortOrigin.NativeRetainedFanNames

/-- Any actual native firing preserves the interpreted producer key of
an old resident not consumed by either principal. No reachability,
well-formedness, pairing policy, or successful-key assumption is needed. -/
theorem key_survives (fire : RefFire o r f s) (node : (n,a) ∈ r.net.nodes)
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId) : key s n a = key r n a := by
  simp only [key,NativeResidualBetaGarbage.record_survives fire node hp hn]

/-- The exact public reader annotation is unchanged, including the none
case and every non-fan tag. This holds for all native rules, not only ANN. -/
theorem labelKey_survives (fire : RefFire o r f s) (node : (n,a) ∈ r.net.nodes)
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId) : labelKey s n a = labelKey r n a := by
  simp only [labelKey,key_survives fire node hp hn]

/-- The shape needed by the ANN layer adapter's RetainedKeys premise.
Equality is oriented from the old annotation to the new annotation. -/
theorem retained_labelKeys (fire : RefFire o r f s) :
    ∀ n a, (n,a) ∈ r.net.nodes → n ≠ f.positiveId → n ≠ f.negativeId →
      labelKey r n a = labelKey s n a :=
  fun _ _ node hp hn => (labelKey_survives fire node hp hn).symm

/-- ANN allocates no nodes, so every post-ANN resident is a survivor and
keeps its exact public key. The ANN decision is an actual frame action;
no equality between the contacting fan keys is assumed or concluded. -/
theorem ann_labelKey (fire : RefFire o r f s)
    (ann : f.action = actionOf .dupPos .dupNeg true) (node : (n,a) ∈ s.net.nodes) :
    labelKey s n a = labelKey r n a := by
  cases fire with
  | @fire p q pos neg rhs active rule =>
    obtain rfl := congrArg Action.positive ann
    obtain rfl := congrArg Action.negative ann
    have decision : o r p q = true := by
      have pairing := congrArg Action.pairing ann
      simpa only [frameOf,actionOf,Bool.and_self,beq_self_eq_true,ite_true,Option.some.injEq] using pairing
    have empty : rhs.nodes = [] := by
      change nativeRhs (o r p q) .dupPos .dupNeg = some rhs at rule
      rw [decision] at rule
      cases rule
      rfl
    rcases FanExchangeGraph.contract_member.mp node with ⟨old,hp,hn⟩ | ⟨slot,allocated,eq⟩
    · exact labelKey_survives (.fire active rule) old hp hn
    · simp [empty] at allocated

end S8S10.PortOrigin.NativeRetainedFanNames
