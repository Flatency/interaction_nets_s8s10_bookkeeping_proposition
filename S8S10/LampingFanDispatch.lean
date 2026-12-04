import Lamping.Lamping.ComputedControlSchemaTable
import S8S10.LampingAmbientFan

namespace S8S10.PortOrigin.LampingFanDispatch

open Lamping.AG
open Lamping.AG.ExposureScheduling (computeControlPairSchema)
open LampingContextCoverage (Domain Visible Covers)
open LampingPrefixObservation (Cells)

/-- Forget the orientation only after running the pinned upstream dispatcher. -/
def decision (s : Schema × Bool) : Option Bool := match s.1 with
  | .fanCancel _ => some true
  | .fanAction .fan _ _ _ => some false
  | _ => none

theorem equal_rule (i : Nat) :
    computeControlPairSchema .fan .fan i i = some (.fanCancel i,false) := by
  simp [computeControlPairSchema]

theorem forward_rule (h : i < j) :
    computeControlPairSchema .fan .fan i j = some (.fanAction .fan i j h,false) := by
  rw [computeControlPairSchema,if_neg (Nat.ne_of_lt h),if_pos h]
  change (if p : i < j then some (Schema.fanAction .fan i j p) else none).map _ = _
  rw [dif_pos h]; rfl

theorem reverse_rule (h : j < i) :
    computeControlPairSchema .fan .fan i j = some (.fanAction .fan j i h,true) := by
  rw [computeControlPairSchema,if_neg (Nat.ne_of_gt h),if_neg (Nat.not_lt_of_ge (Nat.le_of_lt h))]
  change (if p : j < i then some (Schema.fanAction .fan j i p) else none).map _ = _
  rw [dif_pos h]; rfl

theorem computed (i j : Nat) :
    (computeControlPairSchema .fan .fan i j).bind decision = some (decide (i = j)) := by
  rcases Nat.lt_trichotomy i j with h|rfl|h
  · simp [forward_rule h,decision,Nat.ne_of_lt h]
  · simp [equal_rule,decision]
  · simp [reverse_rule h,decision,Nat.ne_of_gt h]

/-- The four-port source test agrees with the actual graph rule table
    when the observed lexical bindings denote visible paths and the outside
    contexts cover the isolated fragment. Neither premise mentions a choice. -/
theorem from_bindings {xs : Cells α} {outside : Domain} (i j : Nat)
    (total : ∀ x y, (xs x y).isSome = true)
    (binding : ∀ x y, BindingChoice.binding xs x y ↔ Visible outside i j x y)
    (covers : ∀ x y, Covers outside i j x y) :
    BindingChoice.select xs = (computeControlPairSchema .fan .fan i j).bind decision := by
  rw [computed]
  have fit := (LampingContextCoverage.fits_iff_covers i j (fun x y _ => binding x y)).mpr
    (fun x y _ => covers x y)
  exact BindingChoice.select_by_occupancy _ total (fun x y => (fit x y (total x y)).symm)

/-- Specialization to two concrete fan vertices and the labelled paths of
    their surrounding upstream graph. Their levels are read from that graph. -/
theorem at_site {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B]
    [Lamping.Graph.FiniteNames W] {g : Lamping.Graph.Net signature N B W}
    (s : LampingRootFanSite.Site g) (pre post : List (Lamping.AG.Endpoint g)) (a b : Context)
    {xs : Cells α} (total : ∀ x y, (xs x y).isSome = true)
    (binding : ∀ x y, BindingChoice.binding xs x y ↔ Labelling g (pre ++ s.segments x y ++ post) a b)
    (covers : ∀ x y, Covers (LampingAmbientFan.outside s pre post a b)
      (g.label s.left.val).index (g.label s.right.val).index x y) :
    BindingChoice.select xs = (computeControlPairSchema .fan .fan
      (g.label s.left.val).index (g.label s.right.val).index).bind decision :=
  from_bindings _ _ total (fun x y => (binding x y).trans (LampingAmbientFan.visible_iff s).symm) covers

end S8S10.PortOrigin.LampingFanDispatch
