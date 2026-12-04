import S8S10.SocketCausalityCore
import S8S10.CommInstalledPorts

namespace S8S10.PortOrigin.CommCausalColumns

open SocketCausality (Tree atNode extract)

abbrev comm := actionOf .dupPos .dupNeg false
abbrev column (p n : Tree) (j : Bool) := Tree.output comm (2 + j.toNat) p n

private theorem after_fire (fire : RefFire o r f u) :
    atNode u = extract r.initialNet (f :: r.past) := by
  have log : u.past = f :: r.past := by cases fire; rfl
  simp only [atNode,fire.initialNet_eq,log]

/-- Read the allocated positive COMM column from the actual incoming
    producer names. No assumption supplies the outgoing producer tree. -/
theorem column_at_fire (fire : RefFire o r f u) (act : f.action = comm)
    (pos : atNode r f.positiveId .dupPos = some p)
    (neg : atNode r f.negativeId .dupNeg = some n) (j : Bool) :
    atNode u (f.before.nextId + (2 + j.toNat)) .dupPos = some (column p n j) := by
  rw [after_fire fire]
  have fresh : ¬ f.before.nextId + (2 + j.toNat) < f.before.nextId := by omega
  simp only [extract,if_neg fresh,Nat.add_sub_cancel_left,act,SocketCausality.rhs]
  change (guard (((nativeRhs false .dupPos .dupNeg).getD default).nodes.lookup
      (2 + j.toNat) == some .dupPos) >>= fun _ =>
    extract r.initialNet r.past f.positiveId .dupPos >>= fun x =>
    extract r.initialNet r.past f.negativeId .dupNeg >>= fun y =>
      some (column x y j)) = _
  have slot : ((nativeRhs false .dupPos .dupNeg).getD default).nodes.lookup
      (2 + j.toNat) = some .dupPos := by cases j <;> rfl
  change extract r.initialNet r.past f.positiveId .dupPos = some p at pos
  change extract r.initialNet r.past f.negativeId .dupNeg = some n at neg
  simp [slot,guard,pos,neg]

/-- Two actual COMM fires along the first allocated positive column yield
    the nested causal tree at the second allocated column, whose node and
    row-to-column wires are also installed in the resulting net.

    The input hypotheses are successful readings of the actual incoming
    producers. This theorem establishes causal provenance, not the existence
    of a legal source reduction, readable source windows, or lexical binding
    semantics for the resulting tree. -/
theorem two_columns (fire₁ : RefFire o r f₁ r₁) (act₁ : f₁.action = comm)
    (fire₂ : RefFire o r₁ f₂ r₂) (act₂ : f₂.action = comm)
    (feeds : f₂.positiveId = f₁.before.nextId + (2 + j₁.toNat))
    (pos : atNode r f₁.positiveId .dupPos = some p)
    (neg : atNode r f₁.negativeId .dupNeg = some n)
    (next : atNode r₁ f₂.negativeId .dupNeg = some n₁) (j₂ : Bool) :
    atNode r₂ (f₂.before.nextId + (2 + j₂.toNat)) .dupPos =
      some (column (column p n j₁) n₁ j₂) ∧
    r₂.net.nodes.lookup (f₂.before.nextId + (2 + j₂.toNat)) = some .dupPos ∧
    ∀ i : Bool, r₂.net.HasWire (.port (f₂.before.nextId + i.toNat) (1 + j₂.toNat))
      (.port (f₂.before.nextId + (2 + j₂.toNat)) (1 + i.toNat)) := by
  have first := column_at_fire fire₁ act₁ pos neg j₁
  rw [← feeds] at first
  exact ⟨column_at_fire fire₂ act₂ first next j₂,
    (CommInstalledPorts.installed_slots fire₂ act₂ false j₂).2,
    fun i => CommInstalledPorts.installed_wire fire₂ act₂ i j₂⟩

end S8S10.PortOrigin.CommCausalColumns
