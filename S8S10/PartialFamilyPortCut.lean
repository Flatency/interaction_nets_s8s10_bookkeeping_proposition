import S8S10.ActualPortReports
import S8S10.LampingObservableBlocks
import S8S10.CompleteFamilyScript
import Lamping.Lambda.LabelFamilyMarkerFreshness

namespace S8S10.PortOrigin.PartialFamilyPortCut

open Lamping
open LampingProjection (encode address direction)
open FiniteSourceHistory (initial run)
open RepresentativePortReplay (FamilyScript)
open Lambda.Labelled (LTerm Label History initLabels)

def identity : Term := .lam (.var 0)
def program : Term := .app (.lam (.app (.var 0) (.var 0))) (.app identity identity)
def cuts : List Source.Addr := [[],[.fn]]
def residual : Term := .app identity (.app identity identity)

theorem closed : program.Closed := by simp [program,identity,Term.Closed,Term.Scoped]

/-- The root duplicates I I. Reducing the left copy leaves the right copy
    as an ordinary redex, and the resulting term still normalizes to I. -/
theorem ordinary : ∃ s, run (initial program) cuts = some s ∧ s.erase = residual ∧ residual.NormalFormOf identity :=
  ⟨_,rfl,rfl,Term.normalizeFor_sound (fuel := 8) (by decide +kernel)⟩

/-- The intermediate syntax has ordinary graph readback at every fresh
    native placement. This is a statement about compilation of the residual. -/
theorem readable (A : Placement) :
    Readback.graphInput? (graphOf (compileRoot A residual)) = some residual :=
  Readback.graphInput_compile A (by simp [residual,identity,Term.Closed,Term.Scoped])

private abbrev ps : List Lambda.Path := [[],[.fn]]
private abbrev original := initLabels (encode program)
private abbrev lastLabel : LTerm := (original.replay ps).get (by decide +kernel)
private theorem labels : History ps original lastLabel :=
  Lambda.Labelled.replay_history (Option.some_get _).symm

private def remaining : Lambda.RedexOcc lastLabel.erase :=
  ⟨[.arg],_,rfl,True.intro⟩

/-- The right copy still has degree 6. Contracting the left copy has
    already introduced an outer marker with that same degree. -/
private theorem marker : ¬lastLabel.OuterBarsSafe (fun d => d ≠ Label.atom 6) := by
  intro safe
  exact safe.2.1.1.2.1 rfl

private theorem addresses (xs : List Lambda.Path) :
    (xs.map address).map (List.map direction) = xs := by
  have inv (p : Lambda.Path) : (address p).map direction = p := by
    induction p with
    | nil => rfl
    | cons b p ih => cases b <;> exact congrArg (_ :: ·) ih
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [inv,ih]

/-- This excludes all groupings of the two paths and all final terms.
    Complete-family marker freshness applies to each proposed grouping,
    while the labels at its endpoint are fixed by the two addresses. -/
theorem not_complete {dst : Lambda.Term} (h : Lambda.ParallelHistory (encode program) dst)
    (whole : Lambda.CompleteDerivation h) : h.derivation.paths.map address ≠ cuts := by
  intro hit
  have exactPaths : h.derivation.paths = ps :=
    (addresses _).symm.trans (congrArg (List.map (List.map direction)) hit)
  obtain ⟨last,hist,erased⟩ := Lambda.Labelled.lift_history h.derivation.valid original rfl
  obtain rfl : last = lastLabel := (exactPaths ▸ hist : History ps original last).deterministic labels
  subst dst
  exact marker (Lambda.Labelled.complete_prefix_outer_bars_fresh (Lambda.Labelled.init_is_INIT (encode program)) h whole
    (exactPaths.symm ▸ labels) remaining rfl)

theorem not_family_script : ¬ FamilyScript program cuts := by
  rintro ⟨v,h,whole,hit⟩
  exact not_complete h whole hit

/-- No labelled execution from the actual initial Flatency encoding has
    this precise script as its endpoint. This does not preclude observing
    individual ports or reading the same syntax after another script. -/
theorem not_point (p : LampingPortContinuation.Point program g ss a raw s) :
    LampingPortContinuation.script raw ≠ cuts := by
  obtain ⟨req,whole,_,paths⟩ := LampingObservableBlocks.of_point closed p
  exact fun hit => not_complete req whole ((congrArg (List.map address) paths).trans hit)

/-- The actual-window reader records a full projected script. In this
    reader the precise two-step script cannot be the script of a report. -/
theorem not_report {D : PortHistory.Decoder} :
    ¬ ActualPortReports.raw D program g k cuts w := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,eq,reading,_⟩
  exact not_point reading.point.2 eq

/-- Completing the second round by contracting the other copy recovers
    an exact complete-family script. -/
theorem completed : FamilyScript program (cuts ++ [[.arg]]) :=
  CompleteFamilyScript.sound (rounds := [[[]],[[.fn],[.arg]]]) (by decide +kernel)

theorem completed_point : ∃ G ss a x s, LampingPortContinuation.Point program G ss a x s ∧
    LampingPortContinuation.script x = cuts ++ [[.arg]] :=
  LampingExactFamilyReplay.point_exists closed completed

end S8S10.PortOrigin.PartialFamilyPortCut
