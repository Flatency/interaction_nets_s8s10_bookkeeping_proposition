import S8S10.ResidualRequests
import S8S10.BeforeFirstMeeting

namespace S8S10.PortOrigin.ResidualCommPatch

open ResidualRequests (Descriptor born)
open GroupedRequestMachine (Record)
open GroupedRequestOrigins (Label localNewborn spread)
open SoleFanAncestry (Fan)

/-- Forks store a dynamic binder request. A travelling front can also
    keep a lambda anchor for readback. -/
def Represents (d : Descriptor) (r : Record) : Prop :=
  if d.front then ∃ anchor, r = some (.front d.physical anchor)
  else r = some (.fork d.physical)

theorem stored (rep : Represents d r) : r.bind Label.request = some d.physical := by
  unfold Represents at rep
  split at rep
  · obtain ⟨_,rfl⟩ := rep
    rfl
  · rw [rep]
    rfl

theorem newborn_sole (d : Descriptor) (patch : nativeRhs bit a b = some rhs)
    (mem : (slot,t) ∈ rhs.nodes) (fan : Fan t) (apart : ¬ (a = .dupPos ∧ b = .dupNeg))
    (moving : (if a = .dupPos then p else n).bind Label.request = some d.physical) :
    Represents d.asFront (localNewborn a b p n rhs slot) :=
  (BeforeFirstMeeting.newborn_front patch mem fan apart).2 moving

private def grid := (nativeRhs false .dupPos .dupNeg).getD default

theorem newborn_comm (outer inner : Descriptor) {p n : Record}
    (hp : Represents outer p) (hn : Represents inner n)
    (patch : nativeRhs false .dupPos .dupNeg = some rhs) (mem : (slot,t) ∈ rhs.nodes) :
    ∃ d, born outer inner slot = some d ∧
      Represents d (localNewborn .dupPos .dupNeg p n rhs slot) := by
  have grid_eq : rhs = grid := (Option.some.inj patch).symm
  subst rhs
  change (slot,t) ∈ [(0,Tag.dupNeg),(1,.dupNeg),(2,.dupPos),(3,.dupPos)] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  have slots : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by
    rcases mem with m|m|m|m <;> simp [m.1]
  change ∃ d, _ ∧ Represents d ((p.bind Label.request).bind
    (fun q => spread grid true .dupNeg q n slot))
  rw [stored hp]
  obtain ⟨q,owner,role⟩ := inner
  cases role with
  | false =>
    obtain rfl : n = some _ := hn
    rcases slots with rfl|rfl|rfl|rfl <;> refine ⟨_,rfl,?_⟩
    · rfl
    · rfl
    · exact ⟨none,rfl⟩
    · exact ⟨none,rfl⟩
  | true =>
    obtain ⟨anchor,rfl⟩ := hn
    rcases slots with rfl|rfl|rfl|rfl <;> refine ⟨_,rfl,?_⟩
    · exact ⟨anchor,rfl⟩
    · exact ⟨anchor,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨none,rfl⟩

end S8S10.PortOrigin.ResidualCommPatch
