import S8S10.NativeLamPendingFrontWitness
import S8S10.NativeLamNonfrontPath

/-! Complete finite actual-child closure for the real pending-front body.
The state records both lexical environment and full fan context. Its reach
constructors impose no branch, key, location or leaf-head restrictions. -/
namespace S8S10.PortOrigin.NativeLamPendingFrontClosure

open NativeLamBalancedFrontWitness
open NativeLamMarkerWitness (bodyPoint f5 fire5 copy_action)
open NativeLamPendingFrontWitness
open NativeLamNonfrontPath (Child)
open NativeRelationalRead (Point)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (positions)
open NativeLamDynamicFrames (Choice)
open NativeLamDynamicCheck (Check)
open FanContext (Context push)

/-- A real abstraction child adds its owner; other child kinds keep the
lexical environment. Child separately specifies the actual chosen port. -/
def childPoint (p : Point Key) (view : Readback.View) (next : Context Key)
    (out : Endpoint) : Point Key :=
  ⟨match view with | .abstraction n => n::p.env | _ => p.env,(out,next)⟩

inductive BodyReach (b : Bool) (ctx : Context Key) : Point Key → Prop where
  | start : BodyReach b ctx (bodyPoint b ctx)
  | step (prior : BodyReach b ctx p)
      (layer : move p.cursor.1 p.cursor.2 = (view,next)) (child : Child view out) :
      BodyReach b ctx (childPoint p view next out)

/-- Three ready states have the request bit on the stack. The seven pending
states retain its branch in the actual producer-selected physical location. -/
inductive Located (b : Bool) (ctx : Context Key) : Point Key → Prop where
  | readyBody : Located b ctx (bodyPoint b ctx)
  | readyMiddle : Located b ctx
      ⟨[18+b.toNat,6,10+b.toNat],(.port 21 0,push (some requestKey) b ctx)⟩
  | readyCopied : Located b ctx (binderPoint b ctx)
  | outerFan : Located b ctx (outerPending b ctx)
  | outerFn : Located b ctx (outerRetained b ctx)
  | outerArg : Located b ctx ⟨[6,10+b.toNat],(.port (14+b.toNat) 1,ctx)⟩
  | lamBody : Located b ctx ⟨[18+b.toNat,6,10+b.toNat],(.port (18+b.toNat) 2,ctx)⟩
  | innerFan : Located b ctx (innerPending b ctx)
  | innerFn : Located b ctx (innerRetained b ctx)
  | innerArg : Located b ctx ⟨[18+b.toNat,6,10+b.toNat],(.port (22+b.toNat) 1,ctx)⟩

/-- Every actual child of each displayed state is again displayed.
The retained-binder and copied-binder terminals have no Child successors. -/
theorem Located.child_closed (location : Located b ctx p)
    (layer : move p.cursor.1 p.cursor.2 = (view,next)) (child : Child view out) :
    Located b ctx (childPoint p view next out) := by
  cases location with
  | readyBody =>
    change move (.port 6 2) (push (some requestKey) b ctx) = _ at layer
    rw [outer_pop b ctx] at layer
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj layer
    cases child
    exact .outerFan
  | readyMiddle =>
    rw [local_pop b ctx] at layer
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj layer
    cases child
    exact .innerFan
  | readyCopied =>
    change move (.port 24 0) (push (some requestKey) b ctx) = _ at layer
    rw [copied_binder] at layer
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj layer
    cases child
  | outerFan =>
    change move (.port 17 (b.toNat+1)) ctx = _ at layer
    rw [outer_application b ctx] at layer
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj layer
    cases child with
    | app_fn => exact .outerFn
    | app_arg => exact .outerArg
  | outerFn =>
    change move (outerRetained b ctx).cursor.1 ctx = _ at layer
    rw [(retained_terminal_reads b ctx).1] at layer
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj layer
    cases child
  | outerArg =>
    rw [intermediate_lambda b ctx] at layer
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj layer
    cases child
    exact .lamBody
  | lamBody =>
    rw [(producer_restorations b ctx).1] at layer
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj layer
    cases child
    exact .readyMiddle
  | innerFan =>
    change move (.port 25 (b.toNat+1)) ctx = _ at layer
    rw [inner_application b ctx] at layer
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj layer
    cases child with
    | app_fn => exact .innerFn
    | app_arg => exact .innerArg
  | innerFn =>
    change move (innerRetained b ctx).cursor.1 ctx = _ at layer
    rw [(retained_terminal_reads b ctx).2.2.1] at layer
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj layer
    cases child
  | innerArg =>
    rw [(producer_restorations b ctx).2] at layer
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj layer
    cases child
    exact .readyCopied

/-- No other cursor, stack or lexical environment is reachable from this
real body entrance, through either actual application child. -/
theorem reachable_located (path : BodyReach b ctx p) : Located b ctx p := by
  induction path with
  | start => exact .readyBody
  | step _ layer child ih => exact ih.child_closed layer child

/-- Existing actual Trace paths embed without any new per-step certificate.
The bridge only follows Trace's four real child constructors. -/
theorem BodyReach.of_trace (path : NativeLamReadTrace.Trace move p owners z)
    (origin : BodyReach b ctx p) : BodyReach b ctx z := by
  revert origin
  induction path with
  | refl => exact fun origin => origin
  | follow layer _ ih =>
    intro origin
    exact ih (.step origin layer .follow)
  | lam layer _ ih =>
    intro origin
    exact ih (.step origin layer .lam)
  | app_fn layer _ ih =>
    intro origin
    exact ih (.step origin layer .app_fn)
  | app_arg layer _ ih =>
    intro origin
    exact ih (.step origin layer .app_arg)

/-- Inspecting copied binder 6 forces the one ready terminal state. This is
proved for every actual descendant, not only a preselected pair of paths. -/
theorem copied_point (path : BodyReach b ctx p)
    (terminal : (move p.cursor.1 p.cursor.2).1 = .binder f5.positiveId) :
    p = binderPoint b ctx := by
  have location := reachable_located path
  cases location <;> cases b <;> first | exact rfl | cases terminal

/-- At any reachable copied query, source-produced restoration supplies the
request head and the precise lexical environment, with no leaf premise. -/
theorem copied_scope (path : BodyReach b ctx p)
    (terminal : (move p.cursor.1 p.cursor.2).1 = .binder f5.positiveId) :
    p.cursor.1 = .port 24 0 ∧ p.env = [18+b.toNat,6,10+b.toNat] ∧
    p.cursor.2 = push (some requestKey) b ctx ∧
    p.cursor.2 (some requestKey) = b :: ctx (some requestKey) := by
  obtain rfl := copied_point path terminal
  exact ⟨rfl,rfl,rfl,by simp [binderPoint,push]⟩

/-- Exact old/new binder index and Choice follow from the finite physical
closure. Actual valid frames plus copied_query derive the new index. -/
theorem copied_choice_positions (path : BodyReach b ctx p)
    (terminal : (move p.cursor.1 p.cursor.2).1 = .binder f5.positiveId) :
    Choice f5 (innerFrames b) b ∧ positions p.env f5.positiveId = [1] ∧
    positions ((innerFrames b).map Prod.snd) (f5.before.nextId+b.toNat) = [1] := by
  obtain rfl := copied_point path terminal
  have choice : Choice f5 (innerFrames b) b := by cases b <;> decide
  have selected := NativeLamDynamicFrames.copied_query fire5 copy_action
    (NativeLamMarkerApplication.frames_valid b) choice
  have same := NativeLamFramePositions.positions_eq selected
  have old : positions ((innerFrames b).map Prod.fst) f5.positiveId = [1] := by cases b <;> rfl
  exact ⟨choice,old,same.symm.trans old⟩

/-- The remaining copied-binder Check is derived uniformly for every actual
body descendant. No old hand-assembled leaf Check is reused. -/
theorem copied_leaf_checked (path : BodyReach b ctx p)
    (terminal : (move p.cursor.1 p.cursor.2).1 = .binder f5.positiveId) :
    Check s5 f5 1 (innerFrames b) p.cursor := by
  have choice := (copied_choice_positions path terminal).1
  obtain rfl := copied_point path terminal
  have key : labelKey s5 f5.negativeId .dupNeg = some requestKey :=
    NativeLamMarkerKeyProduction.produced_key_names.1
  change (match push (some requestKey) b ctx (labelKey s5 f5.negativeId .dupNeg) with
    | [] => False | bit::_ => Choice f5 (innerFrames b) bit)
  rw [key]
  simpa only [push,ite_true] using choice

end S8S10.PortOrigin.NativeLamPendingFrontClosure
