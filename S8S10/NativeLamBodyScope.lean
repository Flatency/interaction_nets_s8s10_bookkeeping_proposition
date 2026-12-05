import S8S10.NativeLamCopyPorts
import S8S10.NativeLamReadTrace
import S8S10.NativeLamObservedGeometry

/-! Physical scope at a lambda body entrance. An observed installed
negative auxiliary identifies its unique copied lambda body, and actual
root descent to that body has entered that very lambda as its newest frame.
No read success, stack head, binder lookup, or complete-check premise occurs. -/
namespace S8S10.PortOrigin.NativeLamBodyScope

open NativeLamCopyPorts (lambdaCopy)
open NativeBalancedFanRead (rawMove action)
open NativeRelationalRead (Point step reposition under)
open NativeLamReadTrace (Trace)
open NativeLamNonfrontPath (Child)

variable [DecidableEq K]

/-- A recursive child at a physical lambda's body can only be produced by
that lambda's abstraction layer. Invalid slots and binder views have no child. -/
theorem body_child {key : Nat → Tag → K}
    (label : Readback.label g n = some .lam)
    (move : rawMove g key e ctx = (view,next))
    (child : Child view (.port n 2)) : view = .abstraction n := by
  have nonstuck : view ≠ .stuck := by cases child <;> intro bad <;> cases bad
  obtain ⟨peer,slot,tag,mate,_⟩ := NativeLamObservedGeometry.raw_nonstuck move nonstuck
  obtain ⟨outSlot,endpoint⟩ := NativeLamObservedGeometry.raw_child_port mate move child
  have same : n = peer := (Endpoint.port.inj endpoint).1
  subst peer
  simp only [rawMove,mate,label,Option.map_some] at move
  rcases slot with _ | _ | slot
  · exact (congrArg Prod.fst move).symm
  · have binder : view = .binder n := (congrArg Prod.fst move).symm
    rw [binder] at child
    cases child
  · have stuck : view = .stuck := (congrArg Prod.fst move).symm
    exact (nonstuck stuck).elim

/-- Local lexical invariant: a body cursor has its physical owner as the
newest actual lexical frame. Other cursor shapes impose no condition. -/
def BodyScoped (n : Nat) (p : Point K) : Prop :=
  p.cursor.1 = .port n 2 → ∃ older, p.env = n :: older

/-- Every actual reader descendant preserves the local body-scope invariant. -/
theorem trace_scoped {key : Nat → Tag → K}
    (path : Trace (rawMove g key) p owners z)
    (label : Readback.label g n = some .lam) :
    BodyScoped n p → BodyScoped n z := by
  induction path with
  | refl => exact id
  | @follow p ctx e owners z move path ih =>
    intro _initial
    apply ih
    intro endpoint
    have impossible := body_child label move (endpoint ▸ (Child.follow : Child (.follow e) e))
    cases impossible
  | @lam p ctx owner owners z move path ih =>
    intro _initial
    apply ih
    intro endpoint
    have same : owner = n := (Endpoint.port.inj endpoint).1
    exact ⟨p.env,by simp only [under,same]⟩
  | @app_fn p ctx fn arg owners z move path ih =>
    intro _initial
    apply ih
    intro endpoint
    have impossible := body_child label move (endpoint ▸ (Child.app_fn : Child (.application fn arg) fn))
    cases impossible
  | @app_arg p ctx fn arg owners z move path ih =>
    intro _initial
    apply ih
    intro endpoint
    have impossible := body_child label move (endpoint ▸ (Child.app_arg : Child (.application fn arg) arg))
    cases impossible

/-- Starting away from this body needs no lexical precondition. In
particular the actual root pin cannot already be a lambda body port. -/
theorem entered_body {key : Nat → Tag → K}
    (path : Trace (rawMove g key) p owners z)
    (label : Readback.label g n = some .lam)
    (start : p.cursor.1 ≠ .port n 2) (terminal : z.cursor.1 = .port n 2) :
    ∃ older, z.env = n :: older :=
  trace_scoped path label (fun bad => (start bad).elim) terminal

theorem root_body {key : Nat → Tag → K}
    (path : Trace (rawMove g key) ⟨env,(.pin root,ctx)⟩ owners z)
    (label : Readback.label g n = some .lam)
    (terminal : z.cursor.1 = .port n 2) : ∃ older, z.env = n :: older :=
  entered_body path label (by intro bad; cases bad) terminal

/-- The installed negative-front auxiliary has exactly one mate: the body
of the lambda with the very same branch bit. No key equality is used. -/
theorem supplying_aux_body (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool)
    (mate : Readback.mate u.net e = some (.port (f.before.nextId+3) (b.toNat+1))) :
    e = .port (f.before.nextId+b.toNat) 2 := by
  have regular := FanNativeWires.Regular.of_wellFormed (edge.wellFormed wf)
  have left := ReadbackSockets.mate_of_wire regular
    ((PassiveReadNormal.mate_wire mate).elim Or.inr Or.inl)
  have right := ReadbackSockets.mate_of_wire regular
    ((NativeLamCopyPorts.installed_wires edge act b).2.elim Or.inr Or.inl)
  exact Option.some.inj (left.symm.trans right)

/-- On an actual root-to-supply descent immediately after a real LAM copy,
the observed negative auxiliary selects the newest entered copied frame. -/
theorem root_supply_frame {key : Nat → Tag → K}
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool)
    (path : Trace (rawMove u.net key) ⟨env,(.pin root,ctx)⟩ owners z)
    (mate : Readback.mate u.net z.cursor.1 =
      some (.port (f.before.nextId+3) (b.toNat+1))) :
    ∃ older, z.env = (f.before.nextId+b.toNat) :: older :=
  root_body path (NativeLamCopyPorts.installed_labels edge act wf b).1
    (supplying_aux_body edge act wf b mate)


/-- Closed compiled reachability supplies the old well-formedness premise;
the supplying frame conclusion requires no separate geometry certificate. -/
theorem root_supply_frame_of_steps {key : Nat → Tag → K}
    (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy) (b : Bool)
    (path : Trace (rawMove u.net key) ⟨env,(.pin root,ctx)⟩ owners z)
    (mate : Readback.mate u.net z.cursor.1 =
      some (.port (f.before.nextId+3) (b.toNat+1))) :
    ∃ older, z.env = (f.before.nextId+b.toNat) :: older :=
  root_supply_frame edge act (reference_compiled_wellFormed closed pre) b path mate

end S8S10.PortOrigin.NativeLamBodyScope
