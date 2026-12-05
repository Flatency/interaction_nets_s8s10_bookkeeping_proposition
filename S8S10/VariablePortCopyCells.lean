import S8S10.VariablePortCopyCore

namespace S8S10.PortOrigin.VariablePortReference

open Source (binderAt)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial)

/-- The actual report cell follows the copied occurrence's lexical owner.
Membership in both port arms is supplied separately; no decoder, native
pairing choice or source-site-to-key correspondence is assumed here. -/
theorem cell_after_copy (before : FiniteSourceHistory.Reach (initial t) s)
    (fire : FiniteSourceHistory.step s cut = some u)
    (redex : RepeatedLocalHistory.subtree s cut = some (.app app (.lam lam body) arg))
    (use : Source.subtermAt body.erase v = some (.var (v.count .body)))
    (useMark : markAt body v = some x) (leafMark : markAt arg q = some y)
    (old : binderAt s.erase (cut ++ .arg :: q) = some a)
    (ports : Ports) (on_port : ports.contains i j (Lineage.inserted x y)) :
    (Lineage.inserted x y,z) ∈ ports.cell u i j ↔
      markAt u (match binderAt arg.erase q with
        | some b => cut ++ (v ++ b)
        | none => a) = some z := by
  rw [mem_cell,owner_after_copy before fire redex use useMark leafMark old]
  exact and_iff_right on_port

end S8S10.PortOrigin.VariablePortReference
