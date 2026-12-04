import S8S10.SocketCausality

namespace S8S10.PortOrigin.ProducerLinearity

open SocketCausality (Tree extract)

/-- A frame used a node with this complete producer tree as a principal.
    The result of the current interaction is not part of the test. -/
def Touches (g : Net Tag) (past : List Frame) (f : Frame) (t : Tree) : Prop :=
  extract g past f.positiveId f.action.positive = some t ∨
  extract g past f.negativeId f.action.negative = some t

/-- Earlier frames are retained in reverse chronological order. -/
def Used (g : Net Tag) : List Frame → Tree → Prop
  | [], _ => False
  | f :: fs, t => Touches g fs f t ∨ Used g fs t

variable {id : Nat}

/-- Any extracted output witnesses consumption of its parents, even when
    the original interaction is far behind the current observation. -/
theorem used_parents (hit : extract g fs id tag = some (.output a slot x y)) :
    Used g fs x ∧ Used g fs y := by
  induction fs with
  | nil =>
    obtain ⟨_,eq,_,_⟩ := SocketCausality.base_input hit
    contradiction
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨left,right⟩ := ih (SocketCausality.old_input old hit).2
      exact ⟨.inr left,.inr right⟩
    · obtain ⟨_,_,_,_,_,px,ny,eq⟩ := SocketCausality.born old hit
      cases eq
      exact ⟨.inl (.inl px),.inl (.inr ny)⟩

theorem used_output (hit : extract g fs id tag = some (.output a slot x y)) :
    Used g fs x := (used_parents hit).1

private theorem used_before_child (h : Used g fs (.output a slot x y)) : Used g fs x := by
  induction fs with
  | nil => exact h.elim
  | cons f fs ih =>
    rcases h with (positive | negative) | old
    · exact .inr (used_output positive)
    · exact .inr (used_output negative)
    · exact .inr (ih old)

private def Unique (g : Net Tag) (fs : List Frame) : Prop :=
  ∀ {i j a b t}, extract g fs i a = some t → extract g fs j b = some t → i = j ∧ a = b

private def Available (g : Net Tag) (fs : List Frame) : Prop :=
  ∀ {i a t}, extract g fs i a = some t → ¬ Used g fs t

/-- Each output names its parent trees and native RHS slot. A fresh output
    cannot coincide with a former output: its positive parent would already
    have been consumed. The seed round-trip establishes the input case. -/
private theorem linear (g : Net Tag) (fs : List Frame) : Unique g fs ∧ Available g fs := by
  induction fs with
  | nil =>
    constructor
    · intro i j a b t first second
      obtain ⟨x,eq,_,left⟩ := SocketCausality.base_input first
      obtain ⟨y,eq',_,right⟩ := SocketCausality.base_input second
      cases eq.symm.trans eq'
      exact Prod.mk.inj (Option.some.inj (left.symm.trans right))
    · exact fun _ _ => False.elim ‹False›
  | cons f fs ih =>
    obtain ⟨unique,available⟩ := ih
    constructor
    · intro i j a b t hi hj
      by_cases pi : i < f.before.nextId <;> by_cases pj : j < f.before.nextId
      · exact unique (SocketCausality.old_input pi hi).2 (SocketCausality.old_input pj hj).2
      · obtain ⟨_,_,_,_,_,parent,_,rfl⟩ := SocketCausality.born pj hj
        exact False.elim (available parent (used_output (SocketCausality.old_input pi hi).2))
      · obtain ⟨_,_,_,_,_,parent,_,rfl⟩ := SocketCausality.born pi hi
        exact False.elim (available parent (used_output (SocketCausality.old_input pj hj).2))
      · obtain ⟨rhs,_,_,rule,tagI,_,_,eq⟩ := SocketCausality.born pi hi
        obtain ⟨rhs',_,_,rule',tagJ,_,_,eq'⟩ := SocketCausality.born pj hj
        have slot := (Tree.output.inj (eq.symm.trans eq')).2.1
        obtain rfl := Option.some.inj (rule.symm.trans rule')
        obtain rfl : i = j := by omega
        exact ⟨rfl,Option.some.inj (tagI.symm.trans tagJ)⟩
    · intro i a t hit used
      by_cases old : i < f.before.nextId
      · obtain ⟨away,prior⟩ := SocketCausality.old_input old hit
        rcases used with (left | right) | earlier
        · exact away.1 (unique prior left).1
        · exact away.2 (unique prior right).1
        · exact available prior earlier
      · obtain ⟨_,_,_,_,_,parent,_,rfl⟩ := SocketCausality.born old hit
        rcases used with (left | right) | earlier
        · exact available parent (used_output left)
        · exact available parent (used_output right)
        · exact available parent (used_before_child earlier)

theorem fresh (hit : extract g fs id tag = some t) : ¬ Used g fs t :=
  (linear g fs).2 hit

theorem unique (left : extract g fs i a = some t) (right : extract g fs j b = some t) :
    i = j ∧ a = b := (linear g fs).1 left right

theorem used_append (before : Used g fs t) (later : List Frame) : Used g (later ++ fs) t := by
  induction later with
  | nil => exact before
  | cons f hs ih => exact Or.inr ih

/-- Once either principal fires, no continuation can expose any node
    bearing its old tree, even if a later allocation reuses its handle. -/
theorem consumed (h : Touches g fs f t) (later : List Frame) :
    extract g (later ++ f :: fs) id tag ≠ some t :=
  fun hit => fresh hit (used_append (show Used g (f :: fs) t from .inl h) later)

end S8S10.PortOrigin.ProducerLinearity
