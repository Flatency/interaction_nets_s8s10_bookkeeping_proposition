import S8S10.BinderSocketBirth
import S8S10.LampingCurrentFamily
import S8S10.NeededResultSpec

namespace S8S10.PortOrigin.BinderSocketBirthReplay

open Lamping
open Development (Mark Marked)
open RepeatedSource (markAt)
open Source (Addr)
open BinderSocketBirth (Pins Window)
open LampingProjection (encode direction address)
open FiniteSourceHistory (run initial step)

abbrev Graph (t : Term) := AG.ActualNet (AG.Boundary (encode t))

/-- Look up both marked occurrences by position and require a real root
    access and lexical loop for this pair in the Lamping graph. -/
def Binds (g : Graph t) (s : Marked) (v b : Mark) : Prop :=
  ∃ q l, markAt s q = some v ∧ markAt s l = some b ∧
    ∃ edges, LampingBindingCursor.LexicalLoop g.net (.inl ()) q l edges

theorem binds_iff {t : Term} {g : Graph t} (start : run (initial t) pre = some s)
    (matches_ : AG.Matches g.net (.inl ()) (encode s.erase)) :
    Binds g s v b ↔ VariablePortReference.owner s v = some b := by
  simp only [Binds,VariablePortReference.owner_iff start,← LampingBindingCursor.binding_iff matches_]

def Transport (p : Pins) (s u : Marked) (l r : Graph t) : Prop :=
  ∀ m ∈ p.rows, ∀ x ∈ p.cols, ∀ b, Binds r u (Lineage.inserted m x) b ↔
    ∃ old, Binds l s x old ∧ SourceCopyOwner.copiedOwner m old = b

theorem transport (start : run (initial t) pre = some s) (w : Window p s cut) (fire : step s cut = some u)
    {l r : Graph t} (before : AG.Matches l.net (.inl ()) (encode s.erase))
    (after_ : AG.Matches r.net (.inl ()) (encode u.erase)) : Transport p s u l r := by
  have end_ : run (initial t) (pre ++ [cut]) = some u := by simp [FiniteSourceHistory.run_append,start,run,fire]
  intro m hm x hx b
  simp only [binds_iff start before,binds_iff end_ after_,(BinderSocketBirth.residual start w fire hm hx).2.2,
    Option.map_eq_some_iff]

private theorem inverse (p : Lambda.Path) : (address p).map direction = p := by
  induction p with
  | nil => rfl
  | cons e ps ih => cases e <;> exact congrArg (_ :: ·) ih

/-- One pair of graphs tests all positive and negative queries, including
    rival binders. Only the replay needs the complete past and singleton
    family check. The source tables work on arbitrary finite scripts. -/
theorem adjacent {t : Term} (ct : t.Closed) (start : run (initial t) pre = some s)
    (prior : RepresentativePortReplay.FamilyScript t pre) (w : Window p s cut) (fire : step s cut = some u)
    (single : LampingProjection.familyAt (encode t) (pre.map (List.map direction)) (cut.map direction) =
      some [cut.map direction]) :
    ∃ (l r : Graph t) (fs : List AG.Schema) (idx : Nat), AG.GraphTrace (AG.ActualNet.initial _) l fs ∧
      AG.GraphStep (.beta idx) l r ∧ Transport p s u l r := by
  obtain ⟨v,h,full,paths⟩ := prior
  obtain ⟨z,ran,term,_⟩ := LampingMarkedPortSpec.complete_history ct h full
  cases Option.some.inj ((paths ▸ ran).symm.trans start)
  subst v
  have script : pre.map (List.map direction) = h.derivation.paths := by
    rw [← paths,List.map_map]
    induction h.derivation.paths with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons,Function.comp_apply,inverse,ih]
  have cutAt := LampingProjection.beta_at fire
  have whole := LampingProjection.whole_of_familyAt h ⟨_,cutAt.redex⟩ (script ▸ single) (Lambda.singleContraction cutAt)
  obtain ⟨l,r,_,_,_,_,_,_,_,_,trace,rewrite,before,after_⟩ :=
    LampingProjection.realize_stage ((LampingProjection.index_scoped _ 0).mpr ct) h full (Lambda.singleContraction cutAt) whole
  exact ⟨l,r,_,_,trace,rewrite,transport start w fire before after_⟩

/-- The variable is selected solely by its ancestry. Even if the next
    suffix makes many copies of its binder, its actual owner projects back
    to the binder fixed by the original birth. No binder-survival premise. -/
theorem later_owner (start : run (initial t) pre = some s) (w : Window p s cut) (fire : step s cut = some u)
    (row : m ∈ p.rows) (col : x ∈ p.cols) (tail : run u rest = some z)
    (leaf : CheckpointPortDescendants.ancestor u rest v = some (Lineage.inserted m x))
    (bound : Source.binderAt z.erase v = some b) (rival : Mark) :
    CheckpointPortDescendants.ancestor u rest b = some rival ↔
      (VariablePortReference.owner s x).map (SourceCopyOwner.copiedOwner m) = some rival := by
  have arrived : run (initial t) (pre ++ [cut]) = some u := by simp [FiniteSourceHistory.run_append,start,run,fire]
  rw [← (BinderSocketBirth.residual start w fire row col).2.2,
    ← CheckpointPortDescendants.selected arrived tail bound leaf,CheckpointPortDescendants.edge_iff tail]
  simp [bound,leaf]

open SourceReportSchedules (reader Reports completion)
open DescendantWindowSpec (add)
open ReachableSourceReference (Represents closedInputs)

/-- Extend these readers with any fixed reports for other encounters.
    The two sides check the same native machine under the same budget. -/
theorem specification_iff (other : Reports) (obs : ReferenceObservation) (B : Implementation L M)
    (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    let D := add BinderSocketBirth.combined other
    let S := add BinderSocketBirth.source other
    (∃ o, Represents (reader D) closedInputs o ∧ MeetsSpec (SourceTableReference.paired (reader D)) o B I phys F obs) ↔
      NeededResultSpec.Reference S obs ∧ PhysicalAddressReadback.Structural (completion S) B I ∧
        CertifiedBookkeepingSpec.Measured S B phys F := by
  dsimp only
  apply Iff.trans _ (NeededResultSpec.specification_iff _ obs B I phys F)
  apply exists_congr
  intro o
  have eq {t : Term} (ct : t.Closed) : reader (add BinderSocketBirth.combined other) t =
      reader (add BinderSocketBirth.source other) t := by
    funext r p n xs rows
    simp only [reader,add,BinderSocketBirth.combined_iff ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun ct => eq ct), LampingCheckpointWires.transfer_closed (fun ct => (eq ct).symm)⟩

end S8S10.PortOrigin.BinderSocketBirthReplay
