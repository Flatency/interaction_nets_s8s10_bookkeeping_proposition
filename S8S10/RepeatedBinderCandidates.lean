import S8S10.LineageLexicalRoots
import S8S10.RepeatedBinderPorts
import S8S10.FanDescriptorOrigins

namespace S8S10.PortOrigin.RepeatedBinderCandidates

/-- Distinct lexical binders survive both reconstructions of the moving requests,
    even if a preceding fan meeting was resolved by a different oracle. -/
theorem comm (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (live : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (hit : RepeatedBinderPorts.matches r p n = true) :
    FrontCopyFanHistory.compareRequests r p n = false ∧ ResidualRequests.compareRequests r p n = false := by
  obtain ⟨pos,neg,hp,hn,rfl,rfl⟩ := RepeatedBinderPorts.requests hit
  obtain ⟨d,hd,ownerP,_⟩ := LineageLexicalRoots.repeated pre live.2.1 (.inl rfl) hp rfl
  obtain ⟨e,he,ownerN,_⟩ := LineageLexicalRoots.repeated pre live.2.2.1 (.inr rfl) hn rfl
  apply FanDescriptorOrigins.distinct hd he
  rw [ownerP,ownerN]
  decide

end S8S10.PortOrigin.RepeatedBinderCandidates
