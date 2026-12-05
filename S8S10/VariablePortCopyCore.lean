import S8S10.VariablePortReferenceCore
import S8S10.LexicalSubtermCore
import S8S10.SourceHistoryPrefix

namespace S8S10.PortOrigin.VariablePortReference

open Source (binderAt)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial run)

/-- At a genuine source substitution an internal binder follows its copy;
    a captured variable still resolves to the enclosing binder.  Read the
    owner mark in the successor at that independently determined address. -/
theorem owner_after_copy (before : FiniteSourceHistory.Reach (initial t) s)
    (fire : FiniteSourceHistory.step s cut = some u)
    (redex : RepeatedLocalHistory.subtree s cut = some (.app app (.lam lam body) arg))
    (use : Source.subtermAt body.erase v = some (.var (v.count .body)))
    (useMark : markAt body v = some x) (leafMark : markAt arg q = some y)
    (old : binderAt s.erase (cut ++ .arg :: q) = some a) :
    owner u (Lineage.inserted x y) = markAt u
      (match binderAt arg.erase q with | some b => cut ++ (v ++ b) | none => a) := by
  have born := RepeatedLocalHistory.subtree_after_step fire
  simp only [RepeatedLocalHistory.contractumAt, redex] at born
  have leaf : markAt u (cut ++ (v ++ q)) = some (Lineage.inserted x y) := by
    rw [DynamicBinderPorts.under (b := Development.inst body arg) born,
      Development.mark_after_inst body arg v q x use useMark,leafMark]
    rfl
  obtain ⟨xs,ran⟩ := before.exists_run
  have after_ := FiniteSourceHistory.reach_of_run (s := initial t) (t := u) (ps := xs ++ [cut])
    (by simp [FiniteSourceHistory.run_append,ran,run,fire])
  have free := SourceMarkWords.preserves after_ (SourceMarkWords.initial_free _)
  cases e : binderAt arg.erase q <;>
    simp [owner,SourceMarkWords.address_of_read free leaf,LexicalSubterm.argument_owner_after fire redex use old,e]

end S8S10.PortOrigin.VariablePortReference
