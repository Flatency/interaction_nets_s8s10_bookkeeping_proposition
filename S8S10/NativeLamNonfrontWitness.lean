import S8S10.NativeLamFanBodyWitness
import S8S10.NativeLamNonfrontBody
import S8S10.NativeLamNonfrontPath

namespace S8S10.PortOrigin.NativeLamNonfrontWitness

open NativeLamFanBodyWitness (s1 s2 f1 closed pre fire1 copy_action entry exterior copiedTerm)
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey fork)

/-- The actual compiler name of the h duplication request in the fixed δδ
    execution. The equalities below compute its retained record and decoder. -/
def requestKey : ForkKey := .input (.site [.fn] (.fork []))

/-- The live request before the copy retains its original compiler fork tree. -/
theorem request_record : record s1 f1.negativeId .dupNeg =
    some (.input (.site [.fn] (.fork []))) := rfl

/-- This includes the decoder flag discarded by labelKey: the actual old
    requesting fan is non-front. -/
theorem request_decoded : (record s1 f1.negativeId .dupNeg).bind fork =
    some (requestKey,false) := rfl

/-- The real retained internal x fan is also non-front, but carries its own
    source name. No arbitrary test labeling is substituted for its history. -/
theorem internal_decoded : (record s1 7 .dupNeg).bind fork =
    some (.input (.site [.arg] (.fork [])),false) := rfl

/-- The actual newly allocated binder front inherits the request key and
    changes the decoder flag to true. -/
theorem binder_front_decoded : (record s2 (f1.before.nextId+2) .dupPos).bind fork =
    some (requestKey,true) := rfl

/-- The actual newly allocated body front has the same key and true flag. -/
theorem body_front_decoded : (record s2 (f1.before.nextId+3) .dupNeg).bind fork =
    some (requestKey,true) := rfl

/-- Two distinct live fan nodes really share a front=true decoded key after
    this reachable copy. Thus non-front uniqueness cannot simply drop its
    false-flag premise or be reapplied to these propagated fronts. -/
theorem distinct_fronts_same_key :
    (10,Tag.dupPos) ∈ s2.net.nodes ∧ (11,Tag.dupNeg) ∈ s2.net.nodes ∧
    10 ≠ (11 : Nat) ∧
    (record s2 10 .dupPos).bind fork = some (requestKey,true) ∧
    (record s2 11 .dupNeg).bind fork = some (requestKey,true) := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,
    binder_front_decoded,body_front_decoded⟩

/-- The old shared application and its two internal-fan routes form a
    geometry-only shape. In particular no per-fan key inequality or
    per-leaf stack-head condition is supplied by this construction. -/
theorem body_shape : NativeLamNonfrontBody.Shape s1 f1 (.port f1.positiveId 2) := by
  obtain ⟨app,fan,appPos,appNeg,fanPos,fanNeg⟩ := NativeLamFanBodyWitness.retained_nodes
  obtain ⟨bodyWire,fnWire,argWire,binderWire⟩ := NativeLamFanBodyWitness.old_body_wires
  exact .app app appPos appNeg bodyWire
    (.dupNeg (c := false) fan fanPos fanNeg fnWire (.outer binderWire))
    (.dupNeg (c := true) fan fanPos fanNeg argWire (.outer binderWire))

open FanContext (Context push)
open NativeBalancedFanRead (rawRead rawMove)

/-- Actual non-front history discharges all stack obligations of this
    geometry for every incoming context, without using the earlier manual
    key-separation proof or its hand-built keyed certificate. -/
theorem automatic_certificate (b : Bool) (ctx : Context (Option ForkKey)) :
    NativeLamFanBodyRead.Body s1 f1 b (.port f1.positiveId 2)
      (push (labelKey s1 f1.negativeId .dupNeg) b ctx) :=
  NativeLamNonfrontBody.certificate (q := requestKey) request_record rfl body_shape b ctx

/-- Both actual branches instantiate the history-derived theorem for any
    common qualified environment and incoming stack. -/
theorem branch_equiv (b : Bool) (env : List Nat) (ctx : Context (Option ForkKey)) (term : Term)
    (oldFresh : 5 ∉ env) (newFresh : 8+b.toNat ∉ env) :
    (∃ fuel, rawRead s1.net (labelKey s1) fuel env ctx (.port 3 b.toNat) = some term) ↔
    (∃ fuel, rawRead s2.net (labelKey s2) fuel env ctx (.port 3 b.toNat) = some term) :=
  NativeLamNonfrontBody.iff_readable (q := requestKey) closed pre fire1 copy_action
    request_record rfl body_shape (entry b) (exterior b) oldFresh newFresh ctx

/-- The old exact-fuel success transfers through the history-derived
    geometry theorem; no successful new read is an input. -/
theorem restored_read (b : Bool) (ctx : Context (Option ForkKey)) :
    ∃ fuel, rawRead s2.net (labelKey s2) fuel [] ctx (.port 3 b.toNat) = some copiedTerm :=
  (branch_equiv b [] ctx copiedTerm (by simp) (by simp)).mp
    ⟨5,(NativeLamFanBodyWitness.reads_at_exact_fuels b ctx).1⟩

open NativeLamNonfrontPath (Cursor Child)

/-- The actual selected entrance takes the request fan and then the old
lambda layer, supplying exactly the context used by BodyReach.start. -/
theorem entry_layers (b : Bool) (ctx : Context (Option ForkKey)) :
    rawMove s1.net (labelKey s1) (.port 3 b.toNat) ctx =
      (.follow (.port 4 0),push (some requestKey) b ctx) ∧
    rawMove s1.net (labelKey s1) (.port 4 0) (push (some requestKey) b ctx) =
      (.abstraction 5,push (some requestKey) b ctx) := by
  cases b <;> constructor <;> rfl

/-- Unrestricted actual recursive descent from this old body entrance,
reached after the actual branch entrance fan and lambda layers. No node
exclusion, key inequality or selected-head invariant is a field. -/
inductive BodyReach (b : Bool) (ctx : Context (Option ForkKey)) : Cursor → Prop where
  | start : BodyReach b ctx (.port 5 2,push (labelKey s1 f1.negativeId .dupNeg) b ctx)
  | step (prior : BodyReach b ctx (e,current))
      (move : rawMove s1.net (labelKey s1) e current = (view,next))
      (child : Child view out) : BodyReach b ctx (out,next)

def BodyEndpoint (e : Endpoint) : Prop :=
  e = .port 5 2 ∨ e = .port 6 0 ∨ e = .port 6 1 ∨ e = .port 7 0

private theorem next_endpoint (site : BodyEndpoint e)
    (move : rawMove s1.net (labelKey s1) e current = (view,next))
    (child : Child view out) : BodyEndpoint out := by
  rcases site with rfl | rfl | rfl | rfl
  · have layer : view = .application (.port 6 0) (.port 6 1) := congrArg Prod.fst move.symm
    subst view
    cases child with
    | app_fn => exact .inr (.inl rfl)
    | app_arg => exact .inr (.inr (.inl rfl))
  · have layer : view = .follow (.port 7 0) := congrArg Prod.fst move.symm
    subst view
    cases child
    exact .inr (.inr (.inr rfl))
  · have layer : view = .follow (.port 7 0) := congrArg Prod.fst move.symm
    subst view
    cases child
    exact .inr (.inr (.inr rfl))
  · have layer : view = .binder 5 := congrArg Prod.fst move.symm
    subst view
    cases child

private theorem inspected_node (site : BodyEndpoint e) :
    ∃ n slot, Readback.mate s1.net e = some (.port n slot) ∧ (n = 6 ∨ n = 7 ∨ n = 5) := by
  rcases site with rfl | rfl | rfl | rfl
  · exact ⟨6,2,rfl,.inl rfl⟩
  · exact ⟨7,1,rfl,.inr (.inl rfl)⟩
  · exact ⟨7,2,rfl,.inr (.inl rfl)⟩
  · exact ⟨5,1,rfl,.inr (.inr rfl)⟩

/-- The actual four-endpoint geometry excludes inspection of request node 4.
Its non-front history therefore preserves the whole request stack along
all these paths, without excluding that node in the reachability relation. -/
theorem reachable_invariant (path : BodyReach b ctx p) :
    BodyEndpoint p.1 ∧ p.2 (some requestKey) = b :: ctx (some requestKey) := by
  induction path with
  | start =>
    refine ⟨.inl rfl,?_⟩
    change push (some requestKey) b ctx (some requestKey) = _
    simp [push]
  | @step e current view next out prior move child ih =>
    obtain ⟨n,slot,mate,nodes⟩ := inspected_node ih.1
    have away : n ≠ f1.negativeId := by
      rcases nodes with rfl | rfl | rfl <;> decide
    have stack := NativeLamNonfrontPath.retained_request_stack
      (q := requestKey) request_record rfl mate away current
    have after : next (some requestKey) = current (some requestKey) := by
      simpa only [move] using stack
    exact ⟨next_endpoint ih.1 move child,after.trans ih.2⟩

/-- A contrary request head cannot occur on an actual descent from this
body start, even though it could be chosen as an unrelated local context. -/
theorem no_reachable_wrong_head (path : BodyReach b ctx p) (tail : List Bool) :
    p.2 (some requestKey) ≠ (!b) :: tail := by
  rw [(reachable_invariant path).2]
  intro wrong
  have same := (List.cons.inj wrong).1
  cases b <;> cases same

theorem wrong_local_unreachable (b : Bool) (ctx other : Context (Option ForkKey)) :
    ¬ BodyReach b ctx (.port 7 0,push (some requestKey) (!b) other) := by
  intro path
  exact no_reachable_wrong_head path (other (some requestKey)) (by simp [push])

end S8S10.PortOrigin.NativeLamNonfrontWitness
