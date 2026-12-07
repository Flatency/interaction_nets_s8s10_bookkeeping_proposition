import S8S10.NativeLamCopyLocalRead
import S8S10.NativeLamIdentityPorts
import S8S10.NativeLamIdentityEnvironment
import S8S10.NativeRelationalRead

/-! A structural, actual LAM-copy subclass: the old lambda body is wired
straight to its own binder. The relation below is built from physical
entrances and body cursors, not from assumed readback results. -/
namespace S8S10.PortOrigin.NativeLamIdentityRead

open NativeBalancedFanRead (rawMove rawRead)
open NativeRetainedFanNames (labelKey)
open NativeLamCopyPorts (lambdaCopy)
open FanContext (Context push)
open NativeReadCorridorTransfer (Skip)
open NativeRelationalRead (Point Alignment Layer reposition under)

abbrev Key := Option LampingReadbackConstruction.ForkKey

variable {b : Bool}

def IdentityBody (r : RefState) (f : Frame) : Prop :=
  r.net.HasWire (.port f.positiveId 2) (.port f.positiveId 1)

/-- The two-point relation tracks a selected external branch and its complete
identity body. Stacks and outer environments are independent on the two
sides; only absence of each selected owner is required. -/
inductive Related (f : Frame) (e : Endpoint) (b : Bool) : Point Key → Point Key → Prop where
  | entry (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env') :
      Related f e b ⟨env,(e,ctx)⟩ ⟨env',(e,ctx')⟩
  | body (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env') :
      Related f e b ⟨f.positiveId::env,(.port f.positiveId 2,ctx)⟩
        ⟨(f.before.nextId+b.toNat)::env',(.port (f.before.nextId+b.toNat) 2,ctx')⟩

private theorem old_enter (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (entry : r.net.HasWire e (.port f.negativeId (b.toNat+1))) (ctx : Context Key) :
    rawMove r.net (labelKey r) e ctx =
      (.follow (.port f.negativeId 0),push (labelKey r f.negativeId .dupNeg) b ctx) := by
  have mate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) entry
  have labels := NativeLamIdentityPorts.old_labels edge act wf
  have slot : NativeAnnCorridor.slot b = b.toNat+1 := by cases b <;> rfl
  simpa only [rawMove,mate,labels.2,Option.map_some,slot] using
    NativeAnnCorridor.enter (labelKey r f.negativeId .dupNeg) b f.negativeId ctx

private theorem old_abstraction (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (ctx : Context Key) :
    rawMove r.net (labelKey r) (.port f.negativeId 0) ctx = (.abstraction f.positiveId,ctx) := by
  simp only [rawMove,NativeLamIdentityPorts.old_principal_mate edge act wf,
    (NativeLamIdentityPorts.old_labels edge act wf).1,Option.map_some]
  rfl

private theorem old_binder (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (identity : IdentityBody r f) (ctx : Context Key) :
    rawMove r.net (labelKey r) (.port f.positiveId 2) ctx = (.binder f.positiveId,ctx) := by
  have mate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) identity
  simp only [rawMove,mate,(NativeLamIdentityPorts.old_labels edge act wf).1,Option.map_some]
  rfl

private theorem new_abstraction (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (entry : r.net.HasWire e (.port f.negativeId (b.toNat+1)))
    (away : e.away f.positiveId f.negativeId) (ctx : Context Key) :
    rawMove u.net (labelKey u) e ctx = (.abstraction (f.before.nextId+b.toNat),ctx) := by
  simp only [rawMove,NativeLamIdentityPorts.branch_entry_mate edge act wf b entry away,
    (NativeLamCopyPorts.installed_labels edge act wf b).1,Option.map_some]
  rfl

/-- Real wiring and retained keys construct the relational certificate.
The old entrance skips one fan layer; the new identity body skips the two
new front layers. No recursive read or index equality is a premise. -/
theorem alignment (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy) (identity : IdentityBody r f)
    (entry : r.net.HasWire e (.port f.negativeId (b.toNat+1)))
    (away : e.away f.positiveId f.negativeId) :
    Alignment (rawMove r.net (labelKey r)) (rawMove u.net (labelKey u)) (Related f e b) := by
  have wf := reference_compiled_wellFormed closed pre
  intro p q related
  cases related with
  | @entry env env' ctx ctx' oldFresh newFresh =>
    refine ⟨1,0,(.port f.negativeId 0,push (labelKey r f.negativeId .dupNeg) b ctx),
      (e,ctx'),.next (old_enter edge act wf entry ctx) .nil,.nil,?_⟩
    exact .lam (old_abstraction edge act wf _) (new_abstraction edge act wf entry away _)
      (.body oldFresh newFresh)
  | @body env env' ctx ctx' oldFresh newFresh =>
    have enter := NativeLamCopyLocalRead.body_enter closed pre edge act b ctx'
    have exit := NativeLamCopyLocalRead.binder_exit closed pre edge act
      (NativeLamIdentityPorts.identity_front_mate edge act wf identity) b ctx'
    refine ⟨0,2,(.port f.positiveId 2,ctx),(.port (f.before.nextId+2) (b.toNat+1),ctx'),
      .nil,.next (q := (.port (f.before.nextId+3) 0,
        push (labelKey r f.negativeId .dupNeg) b ctx')) enter (.next exit .nil),?_⟩
    exact .binder (old_binder edge act wf identity ctx)
      (NativeLamCopyLocalRead.selected_binder closed pre edge act b ctx')
      (NativeLamIdentityEnvironment.identity_positions_eq oldFresh newFresh)

/-- Complete finite readback from any exterior branch entrance is preserved,
for arbitrary independent incoming stacks and qualified outer environments.
Only structural identity wiring and owner freshness are assumed. -/
theorem iff_readable (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy) (identity : IdentityBody r f)
    (entry : r.net.HasWire e (.port f.negativeId (b.toNat+1)))
    (away : e.away f.positiveId f.negativeId)
    (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env')
    (ctx ctx' : Context Key) :
    (∃ fuel, rawRead r.net (labelKey r) fuel env ctx e = some term) ↔
      (∃ fuel, rawRead u.net (labelKey u) fuel env' ctx' e = some term) :=
  NativeRelationalRead.iff_readable (alignment closed pre edge act identity entry away)
    (Related.entry (ctx := ctx) (ctx' := ctx') oldFresh newFresh)

/-- This structural class is readable, not merely equivalent on an empty
set of successful reads: the complete term is λ.0 in three old or four new
reader layers, independently of the incoming stacks. -/
theorem reads_identity (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy) (identity : IdentityBody r f)
    (entry : r.net.HasWire e (.port f.negativeId (b.toNat+1)))
    (away : e.away f.positiveId f.negativeId)
    (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env')
    (ctx ctx' : Context Key) :
    rawRead r.net (labelKey r) 3 env ctx e = some (.lam (.var 0)) ∧
    rawRead u.net (labelKey u) 4 env' ctx' e = some (.lam (.var 0)) := by
  have wf := reference_compiled_wellFormed closed pre
  constructor
  · simp only [rawRead,NativeBalancedFanRead.decode.eq_2,old_enter edge act wf entry ctx,
      old_abstraction edge act wf,old_binder edge act wf identity,
      NativeLamIdentityEnvironment.head_positions oldFresh]
    rfl
  · simp only [rawRead,NativeBalancedFanRead.decode.eq_2,new_abstraction edge act wf entry away ctx',
      NativeLamCopyLocalRead.body_enter closed pre edge act b ctx',
      NativeLamCopyLocalRead.binder_exit closed pre edge act
        (NativeLamIdentityPorts.identity_front_mate edge act wf identity) b ctx',
      NativeLamCopyLocalRead.selected_binder closed pre edge act b ctx',
      NativeLamIdentityEnvironment.head_positions newFresh]
    rfl

/-- A successful old identity read itself proves that the old owner is not
already in the outer environment. No uniqueness or index premise is needed. -/
theorem old_success_shape (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (identity : IdentityBody r f)
    (entry : r.net.HasWire e (.port f.negativeId (b.toNat+1)))
    (hit : rawRead r.net (labelKey r) fuel env ctx e = some term) :
    term = .lam (.var 0) ∧ f.positiveId ∉ env := by
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,old_enter edge act wf entry ctx] at hit
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [NativeBalancedFanRead.decode.eq_2,old_abstraction edge act wf] at hit
      obtain ⟨body,bodyHit,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨rfl,absent⟩ := NativeLamIdentityEnvironment.binder_success
        (old_binder edge act wf identity _) bodyHit
      exact ⟨rfl,absent⟩

/-- A lexical environment made of actual pre-step resident owners. -/
def ResidentEnv (g : Net Tag) (env : List Nat) : Prop :=
  ∀ n ∈ env, ∃ a, (n,a) ∈ g.nodes

/-- Allocation alone keeps a copied lambda out of every old resident
lexical environment, even one with repeated old owners. -/
theorem new_owner_fresh (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (resident : ResidentEnv r.net env) (b : Bool) : f.before.nextId+b.toNat ∉ env := by
  intro mem
  obtain ⟨tag,live⟩ := resident _ mem
  have lt := r.net.lt_nextId_of_mem live
  rw [← (NativeLamCopyPorts.after_fire edge act).1] at lt
  omega

/-- Successful old readback transfers without assuming an environment
association: the old success proves old-owner freshness, and residency plus
allocation proves new-owner freshness. The new outer environment and stack
may be independently chosen. -/
theorem forward_of_success (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy) (identity : IdentityBody r f)
    (entry : r.net.HasWire e (.port f.negativeId (b.toNat+1)))
    (away : e.away f.positiveId f.negativeId) (resident : ResidentEnv r.net env')
    (hit : rawRead r.net (labelKey r) fuel env ctx e = some term) (ctx' : Context Key) :
    ∃ newFuel, rawRead u.net (labelKey u) newFuel env' ctx' e = some term := by
  have oldFresh := (old_success_shape edge act (reference_compiled_wellFormed closed pre)
    identity entry hit).2
  exact (iff_readable closed pre edge act identity entry away oldFresh
    (new_owner_fresh edge act resident b) ctx ctx').mp ⟨fuel,hit⟩

end S8S10.PortOrigin.NativeLamIdentityRead
