import S8S10.SpreadCopyBinding
import S8S10.NestedSpreadReplay

namespace S8S10.PortOrigin.SpreadCopyMeeting

open Schedule (Steps Trace)
open FrontCopyFanHistory (compareRequests)

def oracle (fallback : Oracle) : Oracle := fun r p n => (query r p n).getD (fallback r p n)

theorem cross (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (hit : locate r p n = some m) : NestedSpreadReplay.Crosses r p n true oracle :=
  NestedSpreadReplay.cross_of_answer ct pre (located ct pre hit).2.2.2.1 (candidate ct pre hit)
    (fun _ => by simp [oracle,answer ct pre hit])

/-- Audit recorded fan encounters by looking up their two actual principals.
    The auditor never compares a supplied pairing bit to an expected bit. -/
def covered : List Frame → Bool
  | [] => true
  | f :: fs => covered fs && (f.action.pairing.isNone || (locate ⟨f.before,fs⟩ f.positiveId f.negativeId).isSome)

private theorem one (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (edge : RefFire compareRequests r f u) (all : covered u.past = true) :
    covered r.past = true ∧ ∀ fallback, RefFire (oracle fallback) r f u := by
  cases edge with
  | @fire i j a b rhs active patch =>
    obtain ⟨before,now⟩ := Bool.and_eq_true_iff.mp all
    refine ⟨before,fun fallback => ?_⟩
    by_cases both : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := both
      change (locate r i j).isSome = true at now
      obtain ⟨m,hit⟩ := Option.isSome_iff_exists.mp now
      have same : oracle fallback r i j = compareRequests r i j := by simp [oracle,answer ct pre hit,candidate ct pre hit]
      simpa only [frameOf,same] using RefFire.fire (oracle := oracle fallback) active (same.symm ▸ patch)
    · exact FixedReference.switch_nonfan (.fire active patch) (by simp [frameOf,actionOf,both]) _

theorem replay (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (run : Trace (RefFire compareRequests) fs r u) (all : covered u.past = true) (fallback : Oracle) :
    Trace (RefFire (oracle fallback)) fs r u := by
  suffices covered r.past = true ∧ Trace (RefFire (oracle fallback)) fs r u from this.2
  induction run generalizing k with
  | nil => exact ⟨all,.nil⟩
  | cons edge _ ih =>
    obtain ⟨clean,tail⟩ := ih (pre.snoc ⟨_,edge⟩) all
    obtain ⟨prior,fire⟩ := one ct pre edge clean
    exact ⟨prior,.cons (fire fallback) tail⟩

end S8S10.PortOrigin.SpreadCopyMeeting
