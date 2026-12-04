import S8S10.SourceSnapshotOrigins
import S8S10.RepeatedRecognition

namespace S8S10.PortOrigin.DynamicSourceCut

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (Reach initial step)
open RepeatedRecognition (CopyKey sourceKey)

/-- Recover the current redex from its dynamic binder and argument marks.
    Check beta availability because a mark can outlive its old redex. -/
def locate (s : Marked) (key : CopyKey) : Option Addr := do
  let owner ← SourceMarkWords.address? s (SourceMarkWords.code key.binder)
  let cut := owner.dropLast
  guard (sourceKey s cut == some key && (step s cut).isSome)
  return cut

theorem locate_iff (path : Reach (initial t) s) :
    locate s key = some cut ↔ sourceKey s cut = some key ∧ (step s cut).isSome = true := by
  constructor
  · intro hit
    unfold locate at hit
    obtain ⟨owner,_,pass⟩ := Option.bind_eq_some_iff.mp hit
    by_cases ok : (sourceKey s owner.dropLast == some key && (step s owner.dropLast).isSome) = true
    · obtain rfl : owner.dropLast = cut := by simpa [guard,ok] using pass
      exact (Bool.and_eq_true_iff.mp ok).imp_left beq_iff_eq.mp
    · simp [guard,ok,failure] at pass
  · rintro ⟨found,enabled⟩
    obtain ⟨a,_,more⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨m,binder,eq⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj eq
    have owner := SourceMarkWords.address_of_read
      (SourceMarkWords.preserves path (SourceMarkWords.initial_free _)) binder
    simp [locate,owner,found,enabled,guard]

theorem unique (path : Reach (initial t) s)
    (left : sourceKey s p = some key) (right : sourceKey s q = some key)
    (lp : (step s p).isSome) (rq : (step s q).isSome) : p = q :=
  Option.some.inj (((locate_iff path).mpr ⟨left,lp⟩).symm.trans ((locate_iff path).mpr ⟨right,rq⟩))

end S8S10.PortOrigin.DynamicSourceCut
