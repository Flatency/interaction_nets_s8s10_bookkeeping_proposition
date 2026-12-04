import S8S10.RetainedReferenceContract
import S8S10.ReferenceFrozenVerdict
import S8S10.ReferenceReadbackVerdict

namespace S8S10.PortOrigin.ReferenceVerdicts

open EagerCopyPortConstruction (ports)
open RetainedReferenceContract (TerminalSound FrozenComplete observation)
open LampingCommCriterion (reports reader GraphCoverage)
open CompletePortLamping (PortMap)
open ReachableSourceReference (Represents closedInputs)

/-- This endpoint had no fan/fan interaction, so changing the port map
cannot restore this observer's terminal soundness. -/
theorem no_port_map_for_observer (P : PortMap) : ¬ TerminalSound P := by
  intro sound
  obtain ⟨_,⟨k,seen⟩,_⟩ := sound ReferenceReadbackVerdict.closed (ReferenceReadbackVerdict.halt (reports P))
  rw [ReferenceReadbackVerdict.unreadable k] at seen
  contradiction

/-- The three negations refer to the very same confirmed reports and retained reader. -/
theorem three_clauses : ¬ GraphCoverage ports ∧ ¬ TerminalSound ports ∧ ¬ FrozenComplete ports :=
  ⟨ReferenceCoverageVerdict.not_graphCoverage,no_port_map_for_observer ports,ReferenceFrozenVerdict.not_conservative⟩

/-- This port map cannot represent the reachable source choices even if the
terminal observer is replaced altogether. -/
theorem no_representing_oracle : ¬ ∃ o, Represents (reader ports) closedInputs o := by
  intro one
  have det := (ReachableSourceReference.exists_iff (fun h => h)).mp one
  exact three_clauses.1 ((LampingCommCriterion.coverage_iff ports).mp ((CommHistoryCompatibility.determined_iff _).mp det))

/-- Every oracle can replay the fourteen ordinary interactions. This
excludes the fixed observer directly at the public adequacy contract. -/
theorem no_oracle_for_observer (meaning : Paired) (o : Oracle) :
    ¬ ReferenceAdequate meaning o observation := by
  intro spec
  have one := ReferenceReadbackVerdict.halt (reports ports)
  obtain ⟨_,raw⟩ := FiniteNativeReplay.fixed one.1
  have path := FixedReference.switch_trace raw (fun f mem =>
    Option.isNone_iff_eq_none.mp ((List.all_eq_true.mp ReferenceReadbackVerdict.schedule.2) f mem)) o
  obtain ⟨_,⟨k,seen⟩,_⟩ := spec.sound ReferenceReadbackVerdict.closed path.steps ((ref_terminal_iff o _).mpr one.2)
  rw [ReferenceReadbackVerdict.unreadable k] at seen
  contradiction

end S8S10.PortOrigin.ReferenceVerdicts
