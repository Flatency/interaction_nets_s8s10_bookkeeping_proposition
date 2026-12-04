import S8S10.NativeOrdinaryAGEndpoint
import S8S10.DemandTransparentRead

/-! The compiled base case for root indexed observations. These adapters
reuse the two compiler correctness theorems; they do not couple native
ports/control cursors with AG access paths or establish rewrite simulation. -/
namespace S8S10.PortOrigin.NativeOrdinaryAGInitial

open Lamping
open LampingProjection (encode)
open Lambda.Labelled (initLabels)
open AddressLampingPaths (Shape shape_iff)
open NativeOrdinaryAGEndpoint (Observations)

/-- Exactly the AG initial graph used by the endpoint theorem. -/
abbrev initialGraph (t : Term) := AG.ActualNet.initial (initLabels (encode t)).erase

/-- Existing AG initial matching, adapted to S8S10 encoding and labels. -/
theorem matching (closed : t.Closed) :
    AG.Matches (initialGraph t).net (.inl ()) (encode t) := by
  have erased := Lambda.Labelled.erase_initLabels (encode t)
  have sourceClosed : Lambda.Closed (initLabels (encode t)).erase :=
    erased.symm ▸ (LampingProjection.index_scoped t 0).mpr closed
  have initial : AG.Matches (initialGraph t).net (.inl ()) (initLabels (encode t)).erase :=
    AG.encode_closed_matches _ sourceClosed 0
  exact Eq.mp (congrArg (fun u => AG.Matches (initialGraph t).net (.inl ()) u) erased) initial

/-- Every indexed constructor observation of any successful compiled root
reading agrees at the same syntax address with the actual AG initial graph.
This concerns root observations, not equality of physical traversal paths. -/
theorem read_shape_iff (A : Placement) (closed : t.Closed)
    (read : DemandTransparentRead.ReadsRoot (compileRoot A t) v)
    (p : Lambda.Path) (s : AG.AccessShape) :
    Shape (initialGraph t) (.inl ()) p s ↔
      (Lambda.subtermAt (encode v) p).map AG.syntaxShape = some s := by
  have same : t = v := (DemandTransparentRead.compile_iff A closed v).mp read
  subst v
  exact shape_iff (matching closed)

/-- A directly callable endpoint witness: the fixed initial AG graph and
its zero-step trace reflect the native root result, with no graph rewrite. -/
theorem of_read (A : Placement) (closed : t.Closed)
    (read : DemandTransparentRead.ReadsRoot (compileRoot A t) v) :
    AG.GraphTrace (initialGraph t) (initialGraph t) [] ∧
      Observations (initialGraph t) (.inl ()) v := by
  refine ⟨.refl _,?_⟩
  intro p node lookup
  exact (read_shape_iff A closed read p _).mpr (by simp only [lookup,Option.map_some])

/-- All APP/LAPP placements and all closed terms initialize the root
observation relation at the existing explicit native fuel bound. -/
theorem compiled (A : Placement) (closed : t.Closed) :
    DemandTransparentRead.readAt (compileRoot A t)
      (Readback.fuelBound (compileRoot A t) + 1) [] (.pin 0) = some t ∧
    AG.GraphTrace (initialGraph t) (initialGraph t) [] ∧
      Observations (initialGraph t) (.inl ()) t := by
  have read := DemandTransparentRead.compile_at_bound A closed
  exact ⟨read,of_read A closed ⟨_,read⟩⟩

end S8S10.PortOrigin.NativeOrdinaryAGInitial
