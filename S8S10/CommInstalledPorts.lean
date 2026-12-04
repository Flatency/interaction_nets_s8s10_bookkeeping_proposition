import S8S10.Machine

namespace S8S10.PortOrigin.CommInstalledPorts

abbrev comm := actionOf .dupPos .dupNeg false

/-- The existing native rule is the only source of the patch. -/
def patch : Net Tag := (nativeRhs false .dupPos .dupNeg).getD default

/-- Both negative rows and positive columns are actual declared RHS slots. -/
theorem slots (i j : Bool) :
    patch.nodes.lookup i.toNat = some .dupNeg ∧
    patch.nodes.lookup (2 + j.toNat) = some .dupPos := by
  cases i <;> cases j <;> exact ⟨rfl,rfl⟩

/-- Physical branch order in the native RHS, before fresh allocation. -/
theorem internal_wire (i j : Bool) :
    patch.HasWire (.port i.toNat (1 + j.toNat))
      (.port (2 + j.toNat) (1 + i.toNat)) := by
  unfold Net.HasWire
  cases i <;> cases j <;> decide

/-- Invert an actual native COMM. Its allocator base, contracted net and
    recorded frame are recovered from RefFire, not supplied as a mock net. -/
theorem after_fire (fire : RefFire o r f u) (act : f.action = comm) :
    f.before = r.net ∧
    u.net = contract nativeSignature r.net f.positiveId f.negativeId .dupPos .dupNeg patch ∧
    u.past = f :: r.past := by
  cases fire with
  | @fire p n pos neg rhs active selected =>
    have hp : pos = .dupPos := congrArg Action.positive act
    have hn : neg = .dupNeg := congrArg Action.negative act
    subst pos; subst neg
    have choice : o r p n = false := Option.some.inj (congrArg Action.pairing act)
    rw [choice] at selected
    cases Option.some.inj selected
    exact ⟨rfl,rfl,rfl⟩

private theorem fresh_lookup (g : Net Tag) (keep : Nat × Tag → Bool) (slot : Nat) :
    (g.nodes.filter keep).lookup (g.nextId + slot) = none := by
  rw [List.lookup_eq_none_iff]
  intro entry mem
  have old := g.lt_nextId_of_mem (List.mem_filter.mp mem).1
  have ne : g.nextId + slot ≠ entry.1 := by omega
  simpa using ne

/-- Exact lookup at the freshly installed rows and columns, even if the
    ambient net has unrelated nodes. Freshness excludes every old entry. -/
theorem installed_slots (fire : RefFire o r f u) (act : f.action = comm) (i j : Bool) :
    u.net.nodes.lookup (f.before.nextId + i.toNat) = some .dupNeg ∧
    u.net.nodes.lookup (f.before.nextId + (2 + j.toNat)) = some .dupPos := by
  obtain ⟨base,net,_⟩ := after_fire fire act
  rw [base,net]
  simp only [contract,List.lookup_append,fresh_lookup,Option.none_or]
  have nodes : patch.nodes = [(0,.dupNeg),(1,.dupNeg),(2,.dupPos),(3,.dupPos)] := rfl
  rw [nodes]
  have skip (k : Nat) : (r.net.nextId + (k+1) == r.net.nextId) = false := by
    apply beq_eq_false_iff_ne.mpr
    omega
  cases i <;> cases j <;> simp [List.lookup_cons,skip 0,skip 1,skip 2]

/-- The four internal auxiliary wires survive the actual native installer.
    Row i uses auxiliary j; column j uses auxiliary i. -/
theorem installed_wire (fire : RefFire o r f u) (act : f.action = comm) (i j : Bool) :
    u.net.HasWire (.port (f.before.nextId + i.toNat) (1 + j.toNat))
      (.port (f.before.nextId + (2 + j.toNat)) (1 + i.toNat)) := by
  obtain ⟨base,net,_⟩ := after_fire fire act
  rw [base,net]
  exact contract_internal_wire _ _ _ _ _ _ (internal_wire i j)

/-- Both ends of each installed wire have the native fan labels at their
    allocated handles. This local theorem makes no source reachability or
    variable/binder interpretation claim. -/
theorem installed (fire : RefFire o r f u) (act : f.action = comm) (i j : Bool) :
    u.net.nodes.lookup (f.before.nextId + i.toNat) = some .dupNeg ∧
    u.net.nodes.lookup (f.before.nextId + (2 + j.toNat)) = some .dupPos ∧
    u.net.HasWire (.port (f.before.nextId + i.toNat) (1 + j.toNat))
      (.port (f.before.nextId + (2 + j.toNat)) (1 + i.toNat)) :=
  ⟨(installed_slots fire act i j).1,(installed_slots fire act i j).2,installed_wire fire act i j⟩

end S8S10.PortOrigin.CommInstalledPorts
