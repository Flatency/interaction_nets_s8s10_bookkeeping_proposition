import S8S10.AddressLampingPaths
import S8S10.VisibleReferenceExamples
import S8S10.InterleavedLampingPaths

namespace S8S10.PortOrigin.AddressReadbackExamples

open Lamping
open InterleavedErasureCollision (rows columns rowsEnd columnsEnd rowsNF columnsNF leaf sources different_binders)
open VisibleTerminalReference (Halt)
open AddressReadback (View Compatible)
open LocalFanPatchReadCollision (bitPolicy residentBit)

abbrev disputed := leaf.map LampingProjection.direction

/-- Losing the distinction just at the disputed variable suffices. Other
    addresses may expose the entire coloured history of each terminal. -/
theorem leaf_blocks {get : View V} (same : get rowsEnd disputed = get columnsEnd disputed) (o : Oracle) :
    ¬ Compatible get o := by
  intro ok
  obtain ⟨l,hl,r,hr⟩ := InterleavedErasureCollision.reference_runs o
  obtain ⟨_,lp,_⟩ := l.labels
  obtain ⟨_,rp,_⟩ := r.labels
  let h := Halt.ofRun sources.1 lp hl
  let j := Halt.ofRun sources.2.1 rp hr
  have clash := ok h j (Halt.ofRun_accepted sources.1 lp hl) (Halt.ofRun_accepted sources.2.1 rp hr)
    ((LampingProjection.lampingResult_iff sources.1).mpr sources.2.2.1)
    ((LampingProjection.lampingResult_iff sources.2.1).mpr sources.2.2.2)
    disputed (.var 1) (.var 0)
    (by rw [LampingProjection.lookup,different_binders.1]; rfl)
    (by rw [LampingProjection.lookup,different_binders.2.1]; rfl) same
  cases clash

/-- The labelled graph is available at *every other address*. Consequently
    the complete family of visible data distinguishes the two runs even
    though no decoder restricted to a single query can solve them. -/
def hideDisputed (r : RefState) (p : Lambda.Path) :=
  if p = disputed then none else some (VisibleReferenceExamples.labelled r)

theorem whole_but_not_at_leaf (o : Oracle) :
    hideDisputed rowsEnd ≠ hideDisputed columnsEnd ∧ ¬ Compatible hideDisputed o := by
  refine ⟨?_,leaf_blocks (by simp [hideDisputed]) o⟩
  intro eq
  have root := congrFun eq []
  have valid : ([] : Lambda.Path) ≠ disputed := by decide
  exact VisibleReferenceExamples.bit_separates.2.2 (Option.some.inj (by simpa only [hideDisputed,if_neg valid] using root))

/-- The actual bit cursor supplies the assembled term and *all* bindings
    on both interleaved inputs, in every maximal physical order. -/
theorem concrete (s : Bool) :
    let t := LocalFanPatchReadCollision.term s
    let v := LocalFanPatchReadCollision.normal s
    ∃ g schemas, AG.GraphTrace (AG.ActualNet.initial (Lambda.Labelled.initLabels (LampingProjection.encode t)).erase) g schemas ∧
      AddressLampingPaths.Normal g (.inl ()) ∧
      ∀ out, Schedule.MaximalRun (RunStep (LocalFanPatch.implementation bitPolicy))
        (start _ LocalFanPatchReadCollision.eager t (LocalFanPatchReadCollision.closed s)) out →
        ∃ h, out = some (19,h) ∧ ∀ raw : Net (LocalFanPatch.Node Bool), graphOf raw = h.val →
          ∃ k, let ask := KeyedRootPaths.probe (raw.mapLabels LocalFanPatch.eraseNode) (residentBit raw) k (LampingTerminalPaths.rootCursor Bool)
               AddressReadback.assemble ask (AddressReadback.depth v) [] = some v ∧
               (∀ p shape, AddressReadback.lookup ask [] p = some shape ↔ AddressLampingPaths.Shape g (.inl ()) p shape) ∧
               ∀ var owner, AddressLampingPaths.Binds ask var owner ↔ Source.binderAt v var = some owner := by
  dsimp only
  obtain ⟨g,schemas,tr,match_,paths⟩ := InterleavedLampingPaths.all_orders s
  have nf : (LocalFanPatchReadCollision.term s).NormalFormOf (LocalFanPatchReadCollision.normal s) := by
    cases s
    · exact sources.2.2.1
    · exact sources.2.2.2
  refine ⟨g,schemas,tr,(AddressLampingPaths.normal_iff match_).mpr ((LampingProjection.betaNF_encode _).mpr nf.2),?_⟩
  intro out run
  obtain ⟨h,done_,bits⟩ := paths out run
  refine ⟨h,done_,?_⟩
  intro raw same
  obtain ⟨k,seen⟩ := (LampingTerminalPaths.covers_iff_read match_).mp (bits raw same).1
  have fit := (AddressReadback.fits_iff (ask := KeyedRootPaths.probe (raw.mapLabels LocalFanPatch.eraseNode)
    (residentBit raw) k (LampingTerminalPaths.rootCursor Bool)) (LocalFanPatchReadCollision.normal s) []).mpr
    (fun p sub found => by simp [KeyedRootPaths.probe_of_read seen,found])
  have cover := (AddressLampingPaths.covered_iff match_).mpr fit
  exact ⟨k,(AddressReadback.assembled ..).mpr ⟨fit,Nat.le_refl _⟩,fun _ _ => AddressLampingPaths.exact_paths match_ cover,
    fun _ _ => (AddressLampingPaths.binds_iff match_ cover).trans (LampingProjection.accessBinds_iff _ _ match_)⟩

end S8S10.PortOrigin.AddressReadbackExamples
