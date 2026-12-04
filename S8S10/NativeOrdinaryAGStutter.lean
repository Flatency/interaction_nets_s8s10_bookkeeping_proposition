import S8S10.NativeOrdinaryAGInitial
import S8S10.DemandSkeletonTransport
import S8S10.CompilerWellFormed

/-! A shape-preserving native trace leaves complete ordinary endpoint
observations on the same actual AG graph. This is not a coupling of partial
reader cursors and does not transport an unreadable interval. -/
namespace S8S10.PortOrigin.NativeOrdinaryAGStutter
open Lamping
open NativeOrdinaryAGEndpoint (Observations)
open NativeOrdinaryAGInitial (initialGraph)
open AffineAdminPatch (shapePreserving)

/-- A trace preserving the ordered ordinary syntax skeleton preserves each
successful native root read, in both directions, against a fixed AG graph. -/
theorem observed_iff {B : Type} [Graph.FiniteNames B]
    (g : AG.ActualNet B) (root : B)
    (path : Schedule.Trace (RefFire o) fs r u)
    (wf : r.net.WellFormed nativeSignature bd)
    (shape : ∀ f ∈ fs, shapePreserving f.action.positive f.action.negative = true) :
    (DemandTransparentRead.ReadsRoot r.net v ∧ Observations g root v) ↔
      (DemandTransparentRead.ReadsRoot u.net v ∧ Observations g root v) := by
  have read : DemandTransparentRead.ReadsRoot r.net v ↔ DemandTransparentRead.ReadsRoot u.net v :=
    DemandSkeletonTransport.read_iff path wf shape
  exact ⟨fun h => ⟨read.mp h.1,h.2⟩, fun h => ⟨read.mpr h.1,h.2⟩⟩

/-- This premise covers the production NFRC cancellation rule; the right-hand
side below is the physical empty-node patch, independent of the pairing bit. -/
theorem nfrc_rhs (bit : Bool) :
    nativeRhs bit .nfrcPos .nfrcNeg = some ⟨[],[(.pin 0,.pin 1)]⟩ := by
  cases bit <;> rfl

theorem nfrc_observed_iff {B : Type} [Graph.FiniteNames B]
    (g : AG.ActualNet B) (root : B) (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (rule : f.action = ⟨.nfrcPos,.nfrcNeg,none⟩) :
    (DemandTransparentRead.ReadsRoot r.net v ∧ Observations g root v) ↔
      (DemandTransparentRead.ReadsRoot u.net v ∧ Observations g root v) := by
  apply observed_iff _ _ (.cons fire .nil) wf
  intro a mem
  have h : a = f := by simpa using mem
  subst a
  rw [rule]
  rfl

/-- From a real compiled start, a shape-preserving native trace still reads
the source and has the actual zero-step AG trace and address observations. -/
theorem compiled_trace {t : Term} (A : Placement) (closed : t.Closed)
    (path : Schedule.Trace (RefFire o) fs (refInit A t) u)
    (shape : ∀ f ∈ fs, shapePreserving f.action.positive f.action.negative = true) :
    DemandTransparentRead.ReadsRoot u.net t ∧ AG.GraphTrace (initialGraph t) (initialGraph t) [] ∧
      Observations (initialGraph t) (.inl ()) t := by
  obtain ⟨atBound,trace,obs⟩ := NativeOrdinaryAGInitial.compiled A closed
  have wf : (refInit A t).net.WellFormed nativeSignature [.neg] :=
    compileRoot_wellFormed A t closed
  have result := (observed_iff (initialGraph t) (.inl ()) path wf shape).mp
    ⟨⟨_,atBound⟩,obs⟩
  exact ⟨result.1,trace,result.2⟩

end S8S10.PortOrigin.NativeOrdinaryAGStutter
