import S8S10.PortHistoryProjection
import S8S10.LampingReferenceFactor

namespace S8S10.PortOrigin.PortHistoryLamping

open Lamping
open Lamping.AG (GraphTrace LabelledGraphProjection)
open Lamping.Lambda.Labelled (LTerm initLabels)
open LampingProjection (encode address AccessBinds)
open LampingReferenceFactor (GraphFor Relation Reach Forward)
open FiniteSourceHistory (initial run)
open PortHistory (History checkpointRead sourceRead)
open LampingAdministrativeBindings (Administrative)
open LampingCheckpointWires (after seed)

/-- The source checkpoint is the projection of this particular labelled
    graph trace. Its script cannot be replaced by an unrelated reduction
    ending at a term with the same normal form. -/
def Checkpoint (t : Term) (G : GraphFor t) (ss : List Lamping.AG.Schema) : Prop :=
  ∃ (label : LTerm) (hist : Lambda.ParallelHistory (initLabels (encode t)).erase label.erase) (s : Development.Marked),
    LabelledGraphProjection (LampingReferenceFactor.initial t) G (.inl ()) ss (initLabels (encode t)) label hist ∧
    run (initial t) (hist.derivation.paths.map address) = some s ∧ encode s.erase = label.erase ∧
    ∀ {H tail}, GraphTrace G H tail → Administrative tail →
      ∀ {q xs u} (h : History t q xs u), hist.derivation.paths.map address <+: h.firstScript →
        h.read (checkpointRead t (hist.derivation.paths.map address) s (AccessBinds H.net (.inl ()))) = h.read (sourceRead t)

theorem of_actual (ct : t.Closed) (pre : GraphTrace (LampingReferenceFactor.initial t) G ss) : Checkpoint t G ss := by
  obtain ⟨label,hist,s,proj,ran,encoded,stable⟩ := LampingAdministrativeBindings.stable_after_prefix ct pre
  refine ⟨label,hist,s,proj,ran,encoded,?_⟩
  intro H tail more aux q xs u h early
  obtain ⟨_,edges,_⟩ := stable more aux
  apply PortHistory.from_checkpoint ran h early
  intro ds v leg a b
  have atEnd : run (initial t) (hist.derivation.paths.map address ++ ds) = some v := by
    simp [FiniteSourceHistory.run_append,ran,leg]
  apply AddressWireTransport.exact_at atEnd
  intro x y
  apply LampingCheckpointWires.after_iff ct ran leg
  intro i j
  simp only [seed,edges,VariablePortReference.owner_iff ran]

/-- A previously fixed upstream prefix is retained. Given the S8S10
    one-step simulation obligation, its extension gives one labelled
    checkpoint for every compatible port query on this finite native run. -/
theorem extend {R : Relation} (one : Forward o R) (ct : t.Closed) (pre : Reach o (refInit A t) r)
    (up : GraphTrace (LampingReferenceFactor.initial t) G ss) (rel : R A t r G)
    (path : Schedule.Steps (RefStep o) n r z) :
    ∃ H tail, GraphTrace G H tail ∧ R A t z H ∧ Checkpoint t H (ss ++ tail) := by
  obtain ⟨H,⟨tail,added⟩,linked⟩ := LampingReferenceFactor.project_from one ct path pre ⟨_,up⟩ rel
  exact ⟨H,tail,added,linked,of_actual ct (up.trans added)⟩

end S8S10.PortOrigin.PortHistoryLamping
