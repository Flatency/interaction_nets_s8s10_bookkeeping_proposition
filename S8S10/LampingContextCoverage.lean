import S8S10.LampingFanRoutes

namespace S8S10.PortOrigin.LampingContextCoverage

open Lamping AG
open LampingFanRoutes (Route Crosses native_support)
open LampingPrefixObservation (Cells)

abbrev Domain := Bool → Bool → Context → Context → Prop

/-- Endpoint contexts supplied by an enclosing graph or a restricted
    family of observations of that graph. -/
def Visible (D : Domain) (i j : Nat) (x y : Bool) : Prop :=
  ∃ a b, D x y a b ∧ Route i j x y a b

/-- Each traversable cell has some representative in the tested context
    domain. The representative may use different endpoint contexts. -/
def Covers (D : Domain) (i j : Nat) (x y : Bool) : Prop :=
  ∀ a b, Route i j x y a b → Visible D i j x y

theorem support_of_visible (h : Visible D i j x y) :
    Patch.supports (decide (i = j)) x y = true := by
  obtain ⟨a,b,_,route⟩ := h
  exact (native_support ..).mpr ⟨a,b,route⟩

/-- A report of lexical occurrences can characterize exactly the visible
    routes and still miss routes in the local fan fragment. This is the
    extra condition used when an empty resolved cell excludes a rewrite. -/
theorem fits_iff_covers {xs : Cells α} {D : Domain} (i j : Nat)
    (aligned : ∀ x y, (xs x y).isSome = true →
      (BindingChoice.binding xs x y ↔ Visible D i j x y)) :
    LampingPrefixMeaning.Fits xs (decide (i = j)) ↔
      ∀ x y, (xs x y).isSome = true → Covers D i j x y := by
  constructor
  · intro fits x y h a b route
    exact (aligned x y h).mp ((fits x y h).mp ((native_support ..).mpr ⟨a,b,route⟩))
  · intro covers x y h
    constructor
    · intro support
      obtain ⟨a,b,route⟩ := (native_support ..).mp support
      exact (aligned x y h).mpr (covers x y h a b route)
    · exact fun binding => support_of_visible ((aligned x y h).mp binding)

theorem empty_excludes (covered : Covers D i j x y) (empty : ¬ Visible D i j x y) :
    Patch.supports (decide (i = j)) x y = false := by
  cases h : Patch.supports (decide (i = j)) x y with
  | false => rfl
  | true =>
    obtain ⟨a,b,route⟩ := (native_support ..).mp h
    exact (empty (covered a b route)).elim

/-- Even allowing all four auxiliary pairs, testing only empty endpoint
    contexts misses every route through an unequal-index fragment. -/
theorem empty_contexts_miss (apart : i ≠ j) (x y : Bool) :
    Crosses i j x y ∧ ¬ Visible (fun _ _ a b => a = Context.empty ∧ b = Context.empty) i j x y := by
  refine ⟨(LampingFanRoutes.crosses_iff ..).mpr (.inl apart),?_⟩
  rintro ⟨_,_,⟨rfl,rfl⟩,route⟩
  exact LampingFanRoutes.no_empty_crossing apart x y route

end S8S10.PortOrigin.LampingContextCoverage
