import S8S10.DemandTransparentRead
import S8S10.Machine
import S8S10.NativeLamChainRead

namespace S8S10.PortOrigin.NativeLamChainWitness

def oracle : Oracle := fun _ _ _ => true
def source : Term := .app (.lam (.app (.var 0) (.var 0))) (.lam (.lam (.var 1)))
def advance (r : RefState) (i j : Nat) (a b : Tag) : RefState :=
  ⟨contract nativeSignature r.net i j a b ((nativeRhs true a b).getD default),
    frameOf oracle r i j a b :: r.past⟩
def s0 : RefState := ⟨compileRoot (fun _ => true) source, []⟩

def f0 := frameOf oracle s0 2 1 .lam .app
def s1 := advance s0 2 1 .lam .app
def f1 := frameOf oracle s1 5 4 .lam .dupNeg
def s2 := advance s1 5 4 .lam .dupNeg

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]

theorem fire0 : RefFire oracle s0 f0 s1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem fire1 : RefFire oracle s1 f1 s2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem pre : Schedule.Steps (RefStep oracle) 1 (refInit (fun _ => true) source) s1 :=
  .cons ⟨f0,fire0⟩ .nil

theorem copy_action : f1.action = actionOf .lam .dupNeg false := rfl

theorem copy_base : f1.before.nextId = 8 := rfl

/-- The copied outer lambda has one actual retained lambda on its body path;
    the retained body returns to the old outer binder. -/
theorem old_chain :
    s1.net.HasWire (.port 5 2) (.port 6 0) ∧
    s1.net.HasWire (.port 6 2) (.port 5 1) ∧
    (6,Tag.lam) ∈ s1.net.nodes ∧ 6 ≠ f1.positiveId ∧ 6 ≠ f1.negativeId := by
  unfold Net.HasWire
  decide +kernel

/-- Both root-side application sockets enter the two actual request branches. -/
theorem entry (b : Bool) :
    s1.net.HasWire (.port 3 b.toNat) (.port f1.negativeId (b.toNat+1)) := by
  cases b <;> unfold Net.HasWire <;> decide +kernel

theorem exterior (b : Bool) :
    (Endpoint.port 3 b.toNat).away f1.positiveId f1.negativeId := by
  unfold Endpoint.away
  cases b <;> decide +kernel

/-- The inner lambda really survives: the new front principals surround its
    existing body path rather than copying or replacing that lambda. -/
theorem new_chain :
    s2.net.HasWire (.port 11 0) (.port 6 0) ∧
    s2.net.HasWire (.port 6 2) (.port 10 0) ∧
    (6,Tag.lam) ∈ s2.net.nodes := by
  unfold Net.HasWire
  decide +kernel

open NativeLamChainRead (BodyChain lams)
open NativeLamIdentityRead (Key)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawRead)
open FanContext (Context)

private theorem walk : BodyChain s1 f1 (.port f1.positiveId 2) [6] :=
  .lam old_chain.2.2.1 old_chain.2.2.2.1 old_chain.2.2.2.2 old_chain.1 (.done old_chain.2.1)

-- Real shared body: the retained node 6 is entered on both copied branches.
theorem old_body_read (ctx : Context Key) :
    rawRead s1.net (labelKey s1) 2 [5] ctx (.port 5 2) = some (.lam (.var 1)) := by
  simpa [lams] using BodyChain.old_read fire1 copy_action
    (reference_compiled_wellFormed closed pre) walk (pref := []) (env := []) (by simp) (by simp) ctx

-- Neither the state relation nor this use assumes a read result or position
-- equality. Both stacks are independent and universally quantified.
theorem branch_equiv (b : Bool) (ctx ctx' : Context Key) (term : Term) :
    (∃ fuel, rawRead s1.net (labelKey s1) fuel [] ctx (.port 3 b.toNat) = some term) ↔
    (∃ fuel, rawRead s2.net (labelKey s2) fuel [] ctx' (.port 3 b.toNat) = some term) :=
  NativeLamChainRead.iff_readable closed pre fire1 copy_action walk (entry b) (exterior b)
    (by simp) (by simp) ctx ctx'

-- Concrete nonvacuity at exact reader fuels for the true compiled event.
theorem reads_at_exact_fuels (b : Bool) (ctx ctx' : Context Key) :
    rawRead s1.net (labelKey s1) 4 [] ctx (.port 3 b.toNat) = some (.lam (.lam (.var 1))) ∧
    rawRead s2.net (labelKey s2) 5 [] ctx' (.port 3 b.toNat) = some (.lam (.lam (.var 1))) := by
  cases b <;> constructor <;> rfl

theorem restored_read (b : Bool) (ctx ctx' : Context Key) :
    ∃ fuel, rawRead s2.net (labelKey s2) fuel [] ctx' (.port 3 b.toNat) = some (.lam (.lam (.var 1))) := by
  apply (NativeLamChainRead.iff_readable (env := []) (env' := []) closed pre fire1 copy_action walk (entry b) (exterior b)
    (by simp) (by simp) ctx ctx').mp
  exact ⟨4,by cases b <;> rfl⟩

theorem keys_are_present : (labelKey s1 4 .dupNeg).isSome ∧
    (labelKey s2 10 .dupPos).isSome ∧ (labelKey s2 11 .dupNeg).isSome := by
  decide +kernel

end S8S10.PortOrigin.NativeLamChainWitness
