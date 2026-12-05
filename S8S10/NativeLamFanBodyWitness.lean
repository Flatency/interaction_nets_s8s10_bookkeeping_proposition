import S8S10.DemandTransparentRead
import S8S10.Machine
import S8S10.NativeKeyedReadCore
import S8S10.NativeRetainedFanNamesCore
import S8S10.NativeLamFanBodyRead

namespace S8S10.PortOrigin.NativeLamFanBodyWitness

def oracle : Oracle := fun _ _ _ => true
def source : Term := .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))
def advance (r : RefState) (i j : Nat) (a b : Tag) : RefState :=
  ⟨contract nativeSignature r.net i j a b ((nativeRhs true a b).getD default),
    frameOf oracle r i j a b :: r.past⟩
def s0 : RefState := ⟨compileRoot (fun _ => true) source, []⟩
def f0 := frameOf oracle s0 2 1 .lam .app
def s1 := advance s0 2 1 .lam .app
def f1 := frameOf oracle s1 5 4 .lam .dupNeg
def s2 := advance s1 5 4 .lam .dupNeg

def copiedTerm : Term := .lam (.app (.var 0) (.var 0))

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]

theorem fire0 : RefFire oracle s0 f0 s1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem fire1 : RefFire oracle s1 f1 s2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem pre : Schedule.Steps (RefStep oracle) 1 (refInit (fun _ => true) source) s1 :=
  .cons ⟨f0,fire0⟩ .nil

theorem copy_action : f1.action = actionOf .lam .dupNeg false := rfl

theorem copy_base : f1.before.nextId = 8 := rfl

/-- Both ordinary application children enter the actual retained x fan,
    whose principal returns to the copied outer lambda's binder. -/
theorem old_body_wires :
    s1.net.HasWire (.port 5 2) (.port 6 2) ∧
    s1.net.HasWire (.port 6 0) (.port 7 1) ∧
    s1.net.HasWire (.port 6 1) (.port 7 2) ∧
    s1.net.HasWire (.port 7 0) (.port 5 1) := by
  unfold Net.HasWire
  decide +kernel

theorem retained_nodes :
    (6,Tag.app) ∈ s1.net.nodes ∧ (7,Tag.dupNeg) ∈ s1.net.nodes ∧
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

/-- The existing application and its internal x fan survive. The retained
    fan's principal is now connected to the new binder front. -/
theorem new_body_wires :
    s2.net.HasWire (.port 11 0) (.port 6 2) ∧
    s2.net.HasWire (.port 6 0) (.port 7 1) ∧
    s2.net.HasWire (.port 6 1) (.port 7 2) ∧
    s2.net.HasWire (.port 7 0) (.port 10 0) ∧
    (6,Tag.app) ∈ s2.net.nodes ∧ (7,Tag.dupNeg) ∈ s2.net.nodes := by
  unfold Net.HasWire
  decide +kernel

open NativeBalancedFanRead (rawRead)
open NativeRetainedFanNames (labelKey)
open LampingReadbackConstruction (ForkKey)
open FanContext (Context push)

/-- These are the actual source-derived retained keys, not a supplied
    labeling: the h request originates in fn, the internal x request in arg. -/
theorem request_key : labelKey s1 4 .dupNeg =
    some (.input (.site [.fn] (.fork []))) := rfl

theorem internal_key : labelKey s1 7 .dupNeg =
    some (.input (.site [.arg] (.fork []))) := rfl

theorem internal_key_survives : labelKey s2 7 .dupNeg = labelKey s1 7 .dupNeg := rfl

theorem front_keys : labelKey s2 10 .dupPos = labelKey s1 4 .dupNeg ∧
    labelKey s2 11 .dupNeg = labelKey s1 4 .dupNeg := ⟨rfl,rfl⟩

theorem keys_distinct : labelKey s1 7 .dupNeg ≠ labelKey s1 4 .dupNeg := by
  decide +kernel

/-- The finite old-graph certificate visits the real internal fan on both
    application branches. Its different retained key leaves the pending
    copied-request head b intact, so each outer leaf is justified locally. -/
theorem body_certificate (b : Bool) (ctx : Context (Option ForkKey)) :
    NativeLamFanBodyRead.Body s1 f1 b (.port f1.positiveId 2)
      (push (labelKey s1 f1.negativeId .dupNeg) b ctx) := by
  obtain ⟨app,fan,appPos,appNeg,fanPos,fanNeg⟩ := retained_nodes
  obtain ⟨bodyWire,fnWire,argWire,binderWire⟩ := old_body_wires
  have selected (c : Bool) : ∃ tail,
      push (labelKey s1 7 .dupNeg) c (push (labelKey s1 4 .dupNeg) b ctx)
        (labelKey s1 4 .dupNeg) = b :: tail := by
    refine ⟨ctx (labelKey s1 4 .dupNeg),?_⟩
    simp only [push,if_neg (Ne.symm keys_distinct)]
    rfl
  exact .app app appPos appNeg bodyWire
    (.dupNeg (c := false) fan fanPos fanNeg fnWire (.outer binderWire (selected false)))
    (.dupNeg (c := true) fan fanPos fanNeg argWire (.outer binderWire (selected true)))

/-- The actual finite certificate instantiates the general theorem for any
    common outer environment excluding the old and selected new owners. -/
theorem branch_equiv (b : Bool) (env : List Nat) (ctx : Context (Option ForkKey)) (term : Term)
    (oldFresh : 5 ∉ env) (newFresh : 8+b.toNat ∉ env) :
    (∃ fuel, rawRead s1.net (labelKey s1) fuel env ctx (.port 3 b.toNat) = some term) ↔
    (∃ fuel, rawRead s2.net (labelKey s2) fuel env ctx (.port 3 b.toNat) = some term) :=
  NativeLamFanBodyRead.iff_readable closed pre fire1 copy_action (body_certificate b ctx)
    (entry b) (exterior b) oldFresh newFresh

/-- Entering the retained x fan does not shadow the pending h branch.
    Both actual copying branches read the complete λx.x x for every common
    incoming stack; no guessed key or successful-read assumption is used. -/
theorem reads_at_exact_fuels (b : Bool) (ctx : Context (Option ForkKey)) :
    rawRead s1.net (labelKey s1) 5 [] ctx (.port 3 b.toNat) = some copiedTerm ∧
    rawRead s2.net (labelKey s2) 6 [] ctx (.port 3 b.toNat) = some copiedTerm := by
  cases b <;> constructor <;> rfl

/-- Transfer consumes the old exact-fuel success through the general
    certificate theorem, rather than assuming success of the new read. -/
theorem restored_read (b : Bool) (ctx : Context (Option ForkKey)) :
    ∃ fuel, rawRead s2.net (labelKey s2) fuel [] ctx (.port 3 b.toNat) = some copiedTerm :=
  (branch_equiv b [] ctx copiedTerm (by simp) (by simp)).mp ⟨5,(reads_at_exact_fuels b ctx).1⟩

/-- The outer-leaf selection condition has content: an intentionally chosen
    local context with the opposite request head makes the new binder front
    select the other copied owner, which is absent from this environment.
    Both graphs and the fan exit are actual, but this is not claimed to be
    a context produced by corresponding complete root traversals. -/
theorem wrong_request_head (b : Bool) (ctx : Context (Option ForkKey)) :
    rawRead s1.net (labelKey s1) 1 [5]
      (push (labelKey s1 4 .dupNeg) (!b) ctx) (.port 7 0) = some (.var 0) ∧
    rawRead s2.net (labelKey s2) 2 [8+b.toNat]
      (push (labelKey s1 4 .dupNeg) (!b) ctx) (.port 7 0) = none := by
  cases b <;> constructor <;> rfl

theorem keys_are_present : (labelKey s1 4 .dupNeg).isSome ∧
    (labelKey s1 7 .dupNeg).isSome ∧ (labelKey s2 7 .dupNeg).isSome ∧
    (labelKey s2 10 .dupPos).isSome ∧ (labelKey s2 11 .dupNeg).isSome := by
  decide +kernel

end S8S10.PortOrigin.NativeLamFanBodyWitness
