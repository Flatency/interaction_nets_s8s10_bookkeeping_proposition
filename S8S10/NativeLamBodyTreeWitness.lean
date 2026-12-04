import S8S10.DemandTransparentRead
import S8S10.Machine
import S8S10.NativeKeyedReadCore
import S8S10.NativeRetainedFanNamesCore
import S8S10.NativeLamBodyTreeRead

namespace S8S10.PortOrigin.NativeLamBodyTreeWitness

def oracle : Oracle := fun _ _ _ => true
def source : Term := .app (.lam (.app (.var 0) (.var 0)))
  (.lam (.app (.lam (.var 0)) (.var 0)))
def advance (r : RefState) (i j : Nat) (a b : Tag) : RefState :=
  ⟨contract nativeSignature r.net i j a b ((nativeRhs true a b).getD default),
    frameOf oracle r i j a b :: r.past⟩
def s0 : RefState := ⟨compileRoot (fun _ => true) source, []⟩

def f0 := frameOf oracle s0 2 1 .lam .app
def s1 := advance s0 2 1 .lam .app
def f1 := frameOf oracle s1 5 4 .lam .dupNeg
def s2 := advance s1 5 4 .lam .dupNeg

def copiedTerm : Term := .lam (.app (.lam (.var 0)) (.var 0))

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]

theorem fire0 : RefFire oracle s0 f0 s1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem fire1 : RefFire oracle s1 f1 s2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem pre : Schedule.Steps (RefStep oracle) 1 (refInit (fun _ => true) source) s1 :=
  .cons ⟨f0,fire0⟩ .nil

theorem copy_action : f1.action = actionOf .lam .dupNeg false := rfl

theorem copy_base : f1.before.nextId = 8 := rfl

/-- The shared retained application reads its function through retained lambda
    7 and that lambda's own binder; its argument points to copied owner 5. -/
theorem old_body_wires :
    s1.net.HasWire (.port 5 2) (.port 6 2) ∧
    s1.net.HasWire (.port 6 0) (.port 7 0) ∧
    s1.net.HasWire (.port 7 2) (.port 7 1) ∧
    s1.net.HasWire (.port 6 1) (.port 5 1) := by
  unfold Net.HasWire
  decide +kernel

theorem retained_nodes :
    (6,Tag.app) ∈ s1.net.nodes ∧ (7,Tag.lam) ∈ s1.net.nodes ∧
    6 ≠ f1.positiveId ∧ 6 ≠ f1.negativeId ∧
    7 ≠ f1.positiveId ∧ 7 ≠ f1.negativeId := by
  decide +kernel

theorem entry (b : Bool) :
    s1.net.HasWire (.port 3 b.toNat) (.port f1.negativeId (b.toNat+1)) := by
  cases b <;> unfold Net.HasWire <;> decide +kernel

theorem exterior (b : Bool) :
    (Endpoint.port 3 b.toNat).away f1.positiveId f1.negativeId := by
  unfold Endpoint.away
  cases b <;> decide +kernel

/-- Only the two outer attachments change. Both ordinary syntax nodes and
    the retained local binder wire survive the actual native copy. -/
theorem new_body_wires :
    s2.net.HasWire (.port 11 0) (.port 6 2) ∧
    s2.net.HasWire (.port 6 0) (.port 7 0) ∧
    s2.net.HasWire (.port 7 2) (.port 7 1) ∧
    s2.net.HasWire (.port 6 1) (.port 10 0) ∧
    (6,Tag.app) ∈ s2.net.nodes ∧ (7,Tag.lam) ∈ s2.net.nodes := by
  unfold Net.HasWire
  decide +kernel

/-- A certificate assembled solely from actual old syntax wires. The
    function branch reads retained lambda 7's own binder, while the argument
    branch reads the copied outer binder. No read result is a premise. -/
theorem body_tree : NativeLamBodyTreeRead.BodyTree s1 f1 (.port f1.positiveId 2) := by
  obtain ⟨app,lam,appPos,appNeg,lamPos,lamNeg⟩ := retained_nodes
  obtain ⟨bodyWire,fnWire,binderWire,argWire⟩ := old_body_wires
  exact .app app appPos appNeg bodyWire
    (.lam lam lamPos lamNeg fnWire (.binder lam lamPos lamNeg binderWire)) (.outer argWire)

open NativeBalancedFanRead (rawRead)
open NativeRetainedFanNames (labelKey)
open LampingReadbackConstruction (ForkKey)
open FanContext (Context)

/-- Concrete nonvacuity for both physical branches, with two independently
    chosen incoming stacks. This is a computation on the actual reachable
    states, separate from the general BodyTree relation certificate. -/
theorem reads_at_exact_fuels (b : Bool) (ctx ctx' : Context (Option ForkKey)) :
    rawRead s1.net (labelKey s1) 5 [] ctx (.port 3 b.toNat) = some copiedTerm ∧
    rawRead s2.net (labelKey s2) 5 [] ctx' (.port 3 b.toNat) = some copiedTerm := by
  cases b <;> constructor <;> rfl

/-- The actual certificate instantiates the general relational theorem on
    both copying branches and arbitrary independent input stacks. -/
theorem branch_equiv (b : Bool) (ctx ctx' : Context (Option ForkKey)) (term : Term) :
    (∃ fuel, rawRead s1.net (labelKey s1) fuel [] ctx (.port 3 b.toNat) = some term) ↔
    (∃ fuel, rawRead s2.net (labelKey s2) fuel [] ctx' (.port 3 b.toNat) = some term) :=
  NativeLamBodyTreeRead.iff_readable closed pre fire1 copy_action body_tree (entry b) (exterior b)
    (by simp) (by simp) ctx ctx'

/-- Transfer uses the old concrete success and the general BodyTree theorem,
    independently of the separate direct computation of the new read. -/
theorem restored_read (b : Bool) (ctx ctx' : Context (Option ForkKey)) :
    ∃ fuel, rawRead s2.net (labelKey s2) fuel [] ctx' (.port 3 b.toNat) = some copiedTerm :=
  (branch_equiv b ctx ctx' copiedTerm).mp ⟨5,(reads_at_exact_fuels b ctx ctx').1⟩

theorem keys_are_present : (labelKey s1 4 .dupNeg).isSome ∧
    (labelKey s2 10 .dupPos).isSome ∧ (labelKey s2 11 .dupNeg).isSome := by
  decide +kernel

end S8S10.PortOrigin.NativeLamBodyTreeWitness
