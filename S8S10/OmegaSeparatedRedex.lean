import S8S10.LampingProjection
import S8S10.ReferenceExamples

namespace S8S10.PortOrigin.OmegaSeparatedRedex

open Lamping
open LampingProjection (encode)
open ReferenceExamples (omega)

private abbrev src := encode omega

private theorem root_only : Lambda.redexPositions src = [[]] := by decide +kernel

private theorem at_root (r : Lambda.RedexOcc src) : r.val = [] := by
  have mem := (Lambda.mem_redexPositions src r.val).mpr r.property
  exact List.mem_singleton.mp (root_only ▸ mem)

private theorem fixed (turn : Lambda.BetaAt src p u) : p = [] ∧ u = src := by
  obtain rfl : p = [] := at_root ⟨p,turn.redex⟩
  have again : Lambda.BetaAt src [] src := ⟨_,_,rfl,rfl⟩
  exact ⟨rfl,turn.unique again⟩

private theorem fixed_history (steps : Lambda.BetaHistory ps s u) (start : s = src) :
    u = src ∧ ps = List.replicate ps.length [] := by
  induction steps with
  | nil => exact ⟨start,rfl⟩
  | cons turn _ ih =>
    subst_vars
    obtain ⟨rfl,same⟩ := fixed turn
    obtain ⟨out,tail⟩ := ih same
    exact ⟨out,congrArg ([] :: ·) tail⟩

/-- Every finite upstream parallel history of Ω ends at Ω itself. Every
    ordinary beta address in its underlying derivation is the root. -/
theorem endpoint {u : Lambda.Term} (h : Lambda.ParallelHistory (encode omega) u) :
    u = encode omega ∧ h.derivation.paths = List.replicate h.derivation.paths.length [] :=
  fixed_history h.derivation.valid rfl

/-- The complete list of live redexes remains the singleton root, even if
    the supplied upstream parallel history contains empty steps. -/
theorem positions {u : Lambda.Term} (h : Lambda.ParallelHistory (encode omega) u) :
    Lambda.redexPositions u = [[]] := (endpoint h).1 ▸ root_only

theorem subsingleton {u : Lambda.Term} (h : Lambda.ParallelHistory (encode omega) u) :
    Subsingleton (Lambda.RedexOcc u) := by
  obtain rfl := (endpoint h).1
  exact ⟨fun a b => Subtype.ext ((at_root a).trans (at_root b).symm)⟩

end S8S10.PortOrigin.OmegaSeparatedRedex
