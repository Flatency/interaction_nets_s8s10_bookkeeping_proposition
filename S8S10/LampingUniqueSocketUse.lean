import S8S10.LampingMarkedWireCheck

namespace S8S10.PortOrigin.LampingUniqueSocketUse

open Source (Addr)
open LampingResidualSockets (window locate)
open Development (Marked)

/-- Each relocated common cut needs a uniquely surviving bound use.
    This is a necessary condition of this particular reader, independent of
    the producer pair, the family and the proposed patch. -/
theorem necessary (hit : window s pins = some w) :
    ∃ old v b, locate s old = some v ∧ Source.binderAt s.erase v = some b := by
  obtain ⟨moved,rel,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨cut,cuts,_⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,first,_⟩ := Option.bind_eq_some_iff.mp cuts
  obtain ⟨_,nonempty,bound,_⟩ := LampingSocketAccess.cut_lexical first
  obtain ⟨v,inside⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨l,pos,rest⟩ := Option.bind_eq_some_iff.mp rel
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp pos
  obtain ⟨uses,fromUses,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨old,_,loc⟩ := LampingMarkedWireCheck.mem_map fromUses inside
  exact ⟨old,v,_,loc,bound _ inside⟩

end S8S10.PortOrigin.LampingUniqueSocketUse
