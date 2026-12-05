import S8S10.NativeCommScopedRoot

/-! A HAND-BUILT well-formed net and explicit key annotations. Not a compiled
source prefix and not the public producer-key interpretation. This separates
the structural scope condition from the older consumer-exclusion condition. -/
namespace S8S10.PortOrigin.NativeCommScopedWitness
open NativeCommScopedRoot
open NativeCommCopiedLocal (Family SafeNext)
open NativeCommFrontAlignment (Key Valid)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove rawRead)
open NativeReadCorridorTransfer (Children)
open LampingReadbackConstruction (ForkKey)
open NativeAnnCorridor (slot)

def p : ForkKey := .input (.site [] (.fork []))
def q : ForkKey := .input (.site [.body] (.fork []))
def g : Net Tag := ⟨[(0,.lam),(1,.dupPos),(2,.dupNeg),(3,.dupNeg),
  (4,.dupPos),(5,.dupNeg),(6,.eraNeg)],
  [(.pin 0,.port 0 0),(.port 0 1,.port 4 1),(.port 0 2,.port 5 1),
   (.port 1 0,.port 2 0),(.port 1 1,.port 3 1),(.port 1 2,.port 2 2),
   (.port 2 1,.port 5 0),(.port 3 0,.port 4 0),(.port 3 2,.port 4 2),
   (.port 5 2,.port 6 0)]⟩
def before : RefState := ⟨g,[]⟩
def oracle : Oracle := fun _ _ _ => false
def frame := frameOf oracle before 1 2 .dupPos .dupNeg
def after : RefState := ⟨contract nativeSignature g 1 2 .dupPos .dupNeg
  ((nativeRhs false .dupPos .dupNeg).getD default),[frame]⟩
def oldKey (n : Nat) (tag : Tag) : Key :=
  if tag == .dupPos || tag == .dupNeg then some (if n == 1 || n == 5 then p else q) else none

def newKey (n : Nat) (tag : Tag) : Key :=
  if n < 7 then oldKey n tag else
    if tag == .dupNeg then some (.copy p (n == 8) q) else some p

def D (e : Endpoint) : Prop :=
  e = .pin 0 ∨ e = .port 0 2 ∨ e = .port 5 0 ∨ e = .port 1 1 ∨
  e = .port 1 2 ∨ e = .port 4 1 ∨ e = .port 4 2

private instance (e : Endpoint) : Decidable (D e) := by unfold D; infer_instance
private instance : Decidable (ActiveAt nativeSignature g 1 2 .dupPos .dupNeg) := by
  unfold ActiveAt Net.HasWire; infer_instance

theorem wellFormed : g.WellFormed nativeSignature [.neg] := by
  unfold Net.WellFormed
  decide +kernel

theorem fire : RefFire oracle before frame after := .fire (by decide +kernel) (by rfl)

theorem key_interface : Keys before after frame oldKey newKey p q := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro i; cases i <;> rfl
  · intro j; cases j <;> rfl
  · intro n tag node _ _
    simp only [before,g,List.mem_cons,List.not_mem_nil,or_false] at node
    rcases node with h | h | h | h | h | h | h <;> cases h <;> rfl

theorem scoped_domain : ScopedDomain before [.neg] frame oldKey p q D := by
  refine ⟨?_,?_,?_⟩
  · intro e inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_,by decide⟩
    · rfl
    · exact ⟨.lam,by decide,by decide⟩
    · exact ⟨.dupNeg,by decide,by decide⟩
    · exact ⟨.dupPos,by decide,by decide⟩
    · exact ⟨.dupPos,by decide,by decide⟩
    · exact ⟨.dupPos,by decide,by decide⟩
    · exact ⟨.dupPos,by decide,by decide⟩
  · intro e d inside wire outside
    have hit := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wellFormed) wire
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine .inl ⟨?_,?_⟩
      · change True; trivial
      · intro ctx; change D (.port 0 2); decide
    · refine .inl ⟨?_,?_⟩
      · change True; trivial
      · intro ctx; change D (.port 5 0); decide
    · have eq : d = .port 2 1 := Option.some.inj (hit.symm.trans (by decide))
      subst d
      exact False.elim (outside.2 rfl)
    · exact .inr ⟨4,3,false,by decide,by decide,by decide,by decide,
        by decide,by decide,rfl,by decide⟩
    · have eq : d = .port 2 2 := Option.some.inj (hit.symm.trans (by decide))
      subst d
      exact False.elim (outside.2 rfl)
    · refine .inl ⟨?_,?_⟩
      · change True; trivial
      · intro ctx; change True; trivial
    · exact .inr ⟨4,3,true,by decide,by decide,by decide,by decide,
        by decide,by decide,rfl,by decide⟩
  · intro _ _ _ _ i
    cases i <;> decide

/-- The retained positive q consumer is actually inside the root traversal. -/
theorem unsafe_middle : ¬ SafeNext before.net oldKey (Family p q) (.port 3 0) := by
  change ¬ ¬ Family p q (some q)
  simp [Family]

/-- No exclusion-only old-reader domain can contain the root. Actual
retained closure and COMM exits force the unsafe q consumer's entrance. -/
theorem no_exclusion_domain : ¬ ∃ E : Endpoint → Prop,
    E (.pin 0) ∧
    (∀ e, E e → SafeNext before.net oldKey (Family p q) e) ∧
    (∀ e d, E e → before.net.HasWire e d → d.away frame.positiveId frame.negativeId →
      ∀ ctx : FanContext.Context Key, Children E (rawMove before.net oldKey e ctx).1) ∧
    (∀ e j, E e → before.net.HasWire e (.port frame.negativeId (slot j)) →
      ∀ i, E (.port frame.positiveId (slot i))) := by
  rintro ⟨E,root,safe,closed,cross⟩
  have body : E (.port 0 2) := closed (.pin 0) (.port 0 0) root (by decide) ⟨by decide,by decide⟩ (fun _ => [])
  have entered : E (.port 5 0) := closed (.port 0 2) (.port 5 1) body (by decide) ⟨by decide,by decide⟩ (fun _ => [])
  have exit : E (.port 1 1) := cross (.port 5 0) false entered (by decide) false
  have mid : E (.port 3 0) := closed (.port 1 1) (.port 3 1) exit (by decide) ⟨by decide,by decide⟩ (fun _ => [])
  exact unsafe_middle (safe _ mid)

/-- Entire finite root-read sets agree for every initial keyed context.
This uses the generic actual-installer theorem with explicit test keys. -/
theorem root_equiv (ctx : FanContext.Context Key) :
    (∃ fuel, rawRead before.net oldKey fuel [] ctx (.pin 0) = some term) ↔
    (∃ fuel, rawRead after.net newKey fuel [] ctx (.pin 0) = some term) :=
  keyed_root_equiv wellFormed fire rfl key_interface (by decide) scoped_domain (by decide) ctx

theorem reads : rawRead before.net oldKey 7 [] (fun _ => []) (.pin 0) = some (.lam (.var 0)) ∧
    rawRead after.net newKey 7 [] (fun _ => []) (.pin 0) = some (.lam (.var 0)) := by decide +kernel

end S8S10.PortOrigin.NativeCommScopedWitness
