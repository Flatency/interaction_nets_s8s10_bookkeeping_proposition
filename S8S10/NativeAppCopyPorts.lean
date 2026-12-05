import S8S10.NativeLamCopyPorts
import S8S10.NativeRetainedFanNamesCore
import S8S10.NativeLamReadTrace

/-! Actual APP-copy installation preserves branch identity through ordinary
application descent: positive result-front branch b reaches copied APP b,
whose argument wire reaches negative argument-front branch b. -/
namespace S8S10.PortOrigin.NativeAppCopyPorts

open NativeBalancedFanRead (rawMove action)
open NativeRetainedFanNames (labelKey)
open LampingReadbackConstruction (ForkKey)
open FanContext (Context push)
open NativeRelationalRead (Point)
open NativeLamReadTrace (Trace)

abbrev appCopy := actionOf .dupPos .app false

def patch : Net Tag := (nativeRhs false .dupPos .app).getD default

theorem native_patch (choice : Bool) : nativeRhs choice .dupPos .app = some patch := by
  cases choice <;> rfl

theorem after_fire (fire : RefFire o r f u) (act : f.action = appCopy) :
    f.before = r.net ∧
    u.net = contract nativeSignature r.net f.positiveId f.negativeId .dupPos .app patch ∧
    u.past = f :: r.past := by
  cases fire with
  | @fire p n pos neg rhs active selected =>
    have hp : pos = .dupPos := congrArg Action.positive act
    have hn : neg = .app := congrArg Action.negative act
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

/-- Slots 0/1 are the two APP copies, 2 is the negative argument front,
and 3 is the positive result front. -/
theorem installed_slots (fire : RefFire o r f u) (act : f.action = appCopy) (b : Bool) :
    u.net.nodes.lookup (f.before.nextId + b.toNat) = some .app ∧
    u.net.nodes.lookup (f.before.nextId + 2) = some .dupNeg ∧
    u.net.nodes.lookup (f.before.nextId + 3) = some .dupPos := by
  obtain ⟨base,net,_⟩ := after_fire fire act
  rw [base,net]
  simp only [contract,List.lookup_append,fresh_lookup,Option.none_or]
  have nodes : patch.nodes = [(0,.app),(1,.app),(2,.dupNeg),(3,.dupPos)] := rfl
  rw [nodes]
  have skip (k : Nat) : (r.net.nextId + (k+1) == r.net.nextId) = false := by
    apply beq_eq_false_iff_ne.mpr
    omega
  cases b <;> simp [List.lookup_cons,skip 0,skip 1,skip 2]

/-- The installed rectangular wires use the same physical branch on the
result and argument sides; no producer-key or stack equality is a premise. -/
theorem installed_wires (fire : RefFire o r f u) (act : f.action = appCopy) (b : Bool) :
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

theorem installed_labels (fire : RefFire o r f u) (act : f.action = appCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool) :
    Readback.label u.net (f.before.nextId + b.toNat) = some .app ∧
    Readback.label u.net (f.before.nextId + 2) = some .dupNeg ∧
    Readback.label u.net (f.before.nextId + 3) = some .dupPos := by
  have regular := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  obtain ⟨app,neg,pos⟩ := installed_slots fire act b
  exact ⟨ReadbackSockets.label_of_mem regular (lookup_mem app),
    ReadbackSockets.label_of_mem regular (lookup_mem neg),
    ReadbackSockets.label_of_mem regular (lookup_mem pos)⟩

/-- Unique actual mates expose APP b at result branch b, then argument
branch b at the selected APP's argument endpoint. -/
theorem branch_mates (fire : RefFire o r f u) (act : f.action = appCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool) :
    Readback.mate u.net (.port (f.before.nextId + 3) (b.toNat + 1)) =
      some (.port (f.before.nextId + b.toNat) 2) ∧
    Readback.mate u.net (.port (f.before.nextId + b.toNat) 1) =
      some (.port (f.before.nextId + 2) (b.toNat + 1)) := by
  have regular := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  obtain ⟨arg,result⟩ := installed_wires fire act b
  exact ⟨ReadbackSockets.mate_of_wire regular (result.elim Or.inr Or.inl),
    ReadbackSockets.mate_of_wire regular arg⟩

/-- Ordinary argument descent preserves the context and pushes the very
branch selected at the positive front, using the actual newborn key. -/
theorem argument_layers (fire : RefFire o r f u) (act : f.action = appCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool) (ctx : Context (Option ForkKey)) :
    rawMove u.net (labelKey u) (.port (f.before.nextId + 3) (b.toNat + 1)) ctx =
      (.application (.port (f.before.nextId + b.toNat) 0)
        (.port (f.before.nextId + b.toNat) 1),ctx) ∧
    rawMove u.net (labelKey u) (.port (f.before.nextId + b.toNat) 1) ctx =
      (.follow (.port (f.before.nextId + 2) 0),
        push (labelKey u (f.before.nextId + 2) .dupNeg) b ctx) := by
  obtain ⟨first,second⟩ := branch_mates fire act wf b
  obtain ⟨app,neg,_⟩ := installed_labels fire act wf b
  constructor
  · simp only [rawMove,first,app,Option.map_some,action,NativeOrdinaryComponentRead.classify]
  · cases b <;> simp only [rawMove,second,neg,Option.map_some] <;> rfl

/-- This is a real APP-argument step followed by a fan step, not a direct
wire or a corridor consisting only of transparent hops. -/
theorem argument_trace (fire : RefFire o r f u) (act : f.action = appCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool)
    (env : List Nat) (ctx : Context (Option ForkKey)) :
    Trace (rawMove u.net (labelKey u))
      ⟨env,(.port (f.before.nextId + 3) (b.toNat + 1),ctx)⟩ []
      ⟨env,(.port (f.before.nextId + 2) 0,
        push (labelKey u (f.before.nextId + 2) .dupNeg) b ctx)⟩ := by
  obtain ⟨app,fan⟩ := argument_layers fire act wf b ctx
  exact .app_arg app (.follow fan .refl)

end S8S10.PortOrigin.NativeAppCopyPorts
