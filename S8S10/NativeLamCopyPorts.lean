import S8S10.Machine
import S8S10.ReadbackSockets
import S8S10.ContractWellFormed

/-! Installed local ports of a real LAM × DUP− firing. The branch bit at
both new fronts names the same freshly allocated lambda. -/
namespace S8S10.PortOrigin.NativeLamCopyPorts

abbrev lambdaCopy := actionOf .lam .dupNeg false

def patch : Net Tag := (nativeRhs false .lam .dupNeg).getD default

theorem native_patch (choice : Bool) : nativeRhs choice .lam .dupNeg = some patch := by
  cases choice <;> rfl

/-- On a real firing these two tags determine the action completely. -/
theorem action_of_tags (fire : RefFire o r f u)
    (lam : f.action.positive = .lam) (dup : f.action.negative = .dupNeg) :
    f.action = lambdaCopy := by
  cases fire with
  | @fire p n pos neg rhs active selected =>
    change pos = .lam at lam
    change neg = .dupNeg at dup
    subst pos; subst neg
    rfl

/-- Recover the actual allocator base and native patch from the firing. -/
theorem after_fire (fire : RefFire o r f u) (act : f.action = lambdaCopy) :
    f.before = r.net ∧
    u.net = contract nativeSignature r.net f.positiveId f.negativeId .lam .dupNeg patch ∧
    u.past = f :: r.past := by
  cases fire with
  | @fire p n pos neg rhs active selected =>
    have hp : pos = .lam := congrArg Action.positive act
    have hn : neg = .dupNeg := congrArg Action.negative act
    subst pos; subst neg
    cases Option.some.inj ((native_patch _).symm.trans selected)
    exact ⟨rfl,rfl,rfl⟩

private theorem fresh_lookup (g : Net Tag) (keep : Nat × Tag → Bool) (slot : Nat) :
    (g.nodes.filter keep).lookup (g.nextId + slot) = none := by
  rw [List.lookup_eq_none_iff]
  intro entry mem
  have old := g.lt_nextId_of_mem (List.mem_filter.mp mem).1
  have ne : g.nextId + slot ≠ entry.1 := by omega
  simpa using ne

/-- The native patch allocates two lambdas and exactly these two fronts. -/
theorem installed_slots (fire : RefFire o r f u) (act : f.action = lambdaCopy) (b : Bool) :
    u.net.nodes.lookup (f.before.nextId + b.toNat) = some .lam ∧
    u.net.nodes.lookup (f.before.nextId + 2) = some .dupPos ∧
    u.net.nodes.lookup (f.before.nextId + 3) = some .dupNeg := by
  obtain ⟨base,net,_⟩ := after_fire fire act
  rw [base,net]
  simp only [contract,List.lookup_append,fresh_lookup,Option.none_or]
  have nodes : patch.nodes = [(0,.lam),(1,.lam),(2,.dupPos),(3,.dupNeg)] := rfl
  rw [nodes]
  have skip (k : Nat) : (r.net.nextId + (k+1) == r.net.nextId) = false := by
    apply beq_eq_false_iff_ne.mpr
    omega
  cases b <;> simp [List.lookup_cons,skip 0,skip 1,skip 2]

/-- Binder and body auxiliary b are incident with the same copied lambda b. -/
theorem installed_wires (fire : RefFire o r f u) (act : f.action = lambdaCopy) (b : Bool) :
    u.net.HasWire (.port (f.before.nextId + b.toNat) 1)
      (.port (f.before.nextId + 2) (b.toNat + 1)) ∧
    u.net.HasWire (.port (f.before.nextId + b.toNat) 2)
      (.port (f.before.nextId + 3) (b.toNat + 1)) := by
  obtain ⟨base,net,_⟩ := after_fire fire act
  rw [base,net]
  constructor <;> apply contract_internal_wire
  all_goals unfold Net.HasWire; cases b <;> decide

private theorem lookup_mem {xs : List (Nat × Tag)} (hit : xs.lookup n = some t) :
    (n,t) ∈ xs := by
  induction xs with
  | nil => cases hit
  | cons cell tail ih =>
    obtain ⟨i,a⟩ := cell
    by_cases eq : n = i
    · subst i
      have tag : a = t := by simpa [List.lookup] using hit
      exact tag ▸ List.mem_cons_self
    · exact .tail _ (ih (by simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using hit))

/-- The executable reader sees the installed node labels, with uniqueness
provided by well-formedness of the actual incoming net. -/
theorem installed_labels (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool) :
    Readback.label u.net (f.before.nextId + b.toNat) = some .lam ∧
    Readback.label u.net (f.before.nextId + 2) = some .dupPos ∧
    Readback.label u.net (f.before.nextId + 3) = some .dupNeg := by
  have regular := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  obtain ⟨lam,pos,neg⟩ := installed_slots fire act b
  exact ⟨ReadbackSockets.label_of_mem regular (lookup_mem lam),
    ReadbackSockets.label_of_mem regular (lookup_mem pos),
    ReadbackSockets.label_of_mem regular (lookup_mem neg)⟩

/-- The new body entrance meets the negative front on its own branch. -/
theorem body_mate (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool) :
    Readback.mate u.net (.port (f.before.nextId + b.toNat) 2) =
      some (.port (f.before.nextId + 3) (b.toNat + 1)) :=
  ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf))
    (installed_wires fire act b).2

/-- The binder wire uses exactly the same branch index as the body wire. -/
theorem binder_mate (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool) :
    Readback.mate u.net (.port (f.before.nextId + b.toNat) 1) =
      some (.port (f.before.nextId + 2) (b.toNat + 1)) :=
  ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf))
    (installed_wires fire act b).1

/-- A branch selected at the positive binder front reaches that branch's
lambda binder; this is the direction used by the keyed executable reader. -/
theorem reverse_binder_mate (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool) :
    Readback.mate u.net (.port (f.before.nextId + 2) (b.toNat + 1)) =
      some (.port (f.before.nextId + b.toNat) 1) := by
  apply ReadbackSockets.mate_of_wire
    (FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf))
  exact (installed_wires fire act b).1.elim Or.inr Or.inl

/-- Equality of the body-side and binder-side owners is precisely equality
of branch bits; no two branch owners are silently identified. -/
theorem branch_identity (base : Nat) (body binder : Bool) :
    base + body.toNat = base + binder.toNat ↔ body = binder := by
  cases body <;> cases binder <;> simp

end S8S10.PortOrigin.NativeLamCopyPorts
