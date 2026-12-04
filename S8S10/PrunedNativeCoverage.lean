import S8S10.NativeFanBudget
import S8S10.NativeUniformBudget

namespace S8S10.PortOrigin.PrunedNativeCoverage

open NativeCoverageTree (agrees next next_fire)
open SourcePrefixReplay (Lookup)
open NativeFanBudget (fanCount)
open Schedule (Steps Terminal)
open FrontCopyFanHistory (compareRequests)

/-- Skip the remaining ordinary histories once every fan interaction in
    one full execution has already been charged on this branch. -/
def visit (q : Lookup) (total : Nat) : Nat → RefState → Bool
  | 0, _ => true
  | h+1, r => if fanCount r = total then true else
      (First.moves r.net).all fun m => agrees q compareRequests r m && visit q total h (next compareRequests r m)

theorem visit_iff (ct : t.Closed) (full : Steps (RefStep compareRequests) n (refInit A t) z)
    (stop : Terminal (RefStep compareRequests) z) (pre : Steps (RefStep compareRequests) k (refInit A t) r) :
    visit q (fanCount z) h r = true ↔ NativeUniformBudget.checkPrefix q compareRequests h r = true := by
  induction h generalizing r k with
  | zero => rfl
  | succ h ih =>
    rw [visit]
    split
    · rename_i spent
      have all := (NativeUniformBudget.checkPrefix_iff
        (q := q) (o := compareRequests) (r := r) (horizon := h+1)).mpr
        (fun _ tail live => (NativeFanBudget.exhausted ct full stop pre spent tail live).elim)
      simp [all]
    · simp only [NativeUniformBudget.checkPrefix,List.all_eq_true]
      constructor <;> intro passed m mem <;>
        obtain ⟨localOk,subtree⟩ := Bool.and_eq_true_iff.mp (passed m mem)
      · exact Bool.and_eq_true_iff.mpr ⟨localOk,(ih (pre.snoc ⟨_,next_fire mem⟩)).mp subtree⟩
      · exact Bool.and_eq_true_iff.mpr ⟨localOk,(ih (pre.snoc ⟨_,next_fire mem⟩)).mpr subtree⟩

def check (q : Lookup) (fuel : Nat) (A : Placement) (t : Term) : Bool :=
  (ReferenceDriver.finish? compareRequests fuel (refInit A t)).any fun z =>
    visit q (fanCount z) fuel (refInit A t)

/-- Pruning changes neither the maximum-length test nor the source answer
    required at any reachable pair, even when the source itself diverges. -/
theorem check_eq (ct : t.Closed) : check q fuel A t = NativeCoverageTree.check q compareRequests fuel (refInit A t) := by
  apply Bool.eq_iff_iff.mpr
  cases done_ : ReferenceDriver.finish? compareRequests fuel (refInit A t) with
  | none =>
    simp only [check,done_,Option.any_none,Bool.false_eq_true,false_iff]
    intro yes
    have len : NativeCoverageTree.Bounded compareRequests fuel (refInit A t) := (NativeCoverageTree.check_iff.mp yes).1
    have possible := (NativeDriverBound.finish_iff_bound ct A fuel).mpr (fun _ _ pre => len pre)
    simp [done_] at possible
  | some z =>
    obtain ⟨⟨_,_,full⟩,stop⟩ := ReferenceDriver.sound done_
    have bound : NativeCoverageTree.Bounded compareRequests fuel (refInit A t) :=
      fun pre => (NativeDriverBound.finish_iff_bound ct A fuel).mp (by simp [done_]) _ _ pre
    simp only [check,done_,Option.any_some]
    exact (visit_iff ct full stop (.nil (s := refInit A t))).trans
      (NativeUniformBudget.check_iff_prefix bound).symm

end S8S10.PortOrigin.PrunedNativeCoverage
