import S8S10.AddressLampingShapeCore

/-! An ordinary successful syntax reading only needs its own indexed positive
observations to be reflected in the *same* reachable AG graph. It does not
require a normal AG graph or total coverage of a separate query. -/
namespace S8S10.PortOrigin.NativeOrdinaryAGEndpoint

open Lamping
open LampingProjection (encode)
open AddressLampingPaths (Shape shape_iff)
open Lambda.Labelled (initLabels)

/-- Match the constructor and, for a variable, its de Bruijn index at each
address in the native observation. No converse coverage is assumed. -/
def Observations {B : Type} [Graph.FiniteNames B] (g : AG.ActualNet B)
    (root : B) (v : Term) : Prop :=
  ∀ p node, Lambda.subtermAt (encode v) p = some node →
    Shape g root p (AG.syntaxShape node)

theorem same_term {B : Type} [Graph.FiniteNames B] {g : AG.ActualNet B} {root : B}
    (seen : Observations g root v) (matching : AG.Matches g.net root (encode u)) : v = u := by
  let ask : AddressReadback.Query := fun p => (Lambda.subtermAt (encode u) p).map AG.syntaxShape
  have left : AddressReadback.Fits ask [] v :=
    (AddressReadback.fits_iff v []).mpr fun p node lookup => (shape_iff matching).mp (seen p node lookup)
  have right : AddressReadback.Fits ask [] u :=
    (AddressReadback.fits_iff u []).mpr fun p node lookup => by simp [ask, lookup]
  exact AddressReadback.unique left right

/-- One finite AG witness, with the native term's indexed observations, yields
an actual source reduct. No `RedexProgress`, `TerminalTransfer`, or normality
premise is required. Constructing that AG witness from a native trace is a
separate simulation obligation. -/
theorem reduces (closed : t.Closed)
    (g : AG.ActualNet (AG.Boundary (initLabels (encode t)).erase))
    (trace : AG.GraphTrace (AG.ActualNet.initial (initLabels (encode t)).erase) g schemas)
    (seen : Observations g (.inl ()) v) : t.Reduces v := by
  obtain ⟨_,_,u,_,_,_,_,path,matching,_⟩ := LampingProjection.project closed g trace
  exact (same_term seen matching).symm ▸ path

/-- The same actual reachable AG endpoint also gives beta conversion. -/
theorem quotient_eq (closed : t.Closed)
    (g : AG.ActualNet (AG.Boundary (initLabels (encode t)).erase))
    (trace : AG.GraphTrace (AG.ActualNet.initial (initLabels (encode t)).erase) g schemas)
    (seen : Observations g (.inl ()) v) : Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  have path := reduces closed g trace seen
  clear seen trace g closed
  induction path with
  | refl => rfl
  | step first _ ih => exact (Quot.sound first).trans ih

end S8S10.PortOrigin.NativeOrdinaryAGEndpoint
