import S8S10.NativeLamCopyEnvironment
import S8S10.NativeLamChainEnvironment

/-! A retained binder's lexical positions are unchanged when a different
    enclosing lambda frame is replaced by its selected copy. The prefix
    and outer environment may repeat the retained binder arbitrarily. -/
namespace S8S10.PortOrigin.NativeLamBodyTreeEnvironment

open NativeBalancedFanRead (positions)

/-- Replacing one unrelated frame preserves every position of the selected
    retained owner. This includes absent and ambiguous binder lookup; no
    freshness condition on the common prefix or outer environment is needed. -/
theorem positions_replace_other (oldAway : owner ≠ old) (newAway : owner ≠ new) :
    positions (pref ++ old :: env) owner = positions (pref ++ new :: env) owner := by
  apply NativeLamCopyEnvironment.positions_eq
  simp only [NativeLamCopyEnvironment.IndexedOwner,List.map_append,List.map_cons,
    beq_eq_false_iff_ne.mpr oldAway.symm,beq_eq_false_iff_ne.mpr newAway.symm]

end S8S10.PortOrigin.NativeLamBodyTreeEnvironment
