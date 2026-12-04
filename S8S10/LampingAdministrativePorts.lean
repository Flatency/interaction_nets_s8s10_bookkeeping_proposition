import S8S10.LampingAdministrativeBindings
import S8S10.EagerBodySources

namespace S8S10.PortOrigin.LampingAdministrativePorts

open Lamping
open LampingProjection (encode AccessBinds)
open Lambda.Labelled (initLabels)
open LampingAdministrativeBindings (Administrative)
open FiniteSourceHistory (initial run)
open LampingCheckpointWires (seed after)
open GroupedResidualLamping (readCells)
open EagerBodySources (combine cells)

/-- The two graph queries may be taken after *different* actual
    administrative continuations of the same upstream prefix. They may
    contain any number of fan/bracket rewrites. The same marked checkpoint
    explains both queries, for all subsequent ordinary source scripts. -/
theorem four_ports {t : Term} (ct : t.Closed) {g : AG.ActualNet (AG.Boundary (initLabels (encode t)).erase)}
    (pre : AG.GraphTrace (AG.ActualNet.initial (initLabels (encode t)).erase) g schemas) :
    ∃ xs base, run (initial t) xs = some base ∧
    ∀ {g₁ g₂ as bs}, AG.GraphTrace g g₁ as → Administrative as → AG.GraphTrace g g₂ bs → Administrative bs →
    ∀ {qs s ds u}, run base qs = some s → run s ds = some u → ∀ positive gate negative,
      combine s (readCells (after (seed base (AccessBinds g₁.net (.inl ()))) base qs) s positive gate)
        (readCells (after (seed base (AccessBinds g₂.net (.inl ()))) base (qs ++ ds)) u positive negative) =
      cells s u positive gate negative := by
  obtain ⟨_,h,base,_,ran,_,all_⟩ := LampingAdministrativeBindings.stable_after_prefix ct pre
  refine ⟨_,base,ran,fun extA a extB b qs s ds u atS atU p c n => ?_⟩
  obtain ⟨_,edgesA,_⟩ := all_ extA a
  obtain ⟨_,edgesB,_⟩ := all_ extB b
  have end_ : run base (qs ++ ds) = some u := by simp [FiniteSourceHistory.run_append,atS,atU]
  rw [GroupedResidualLamping.read_eq (fun _ _ => LampingCheckpointWires.after_iff ct ran atS ?_),
    GroupedResidualLamping.read_eq (fun _ _ => LampingCheckpointWires.after_iff ct ran end_ ?_)]
  · rfl
  all_goals intro y a; simp only [seed,edgesA,edgesB,VariablePortReference.owner_iff ran]
  
end S8S10.PortOrigin.LampingAdministrativePorts
