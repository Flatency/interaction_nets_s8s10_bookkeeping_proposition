import S8S10.NativeLamBodyTreeRead
import S8S10.NativeLamFanBodyPorts
import S8S10.NativeLamFanStack

/-! Conditional finite readback for shared bodies containing real retained
fans. Every structural premise examines old wiring and the old keyed stack.
The installed wires and retained keys are consequences of the actual fire. -/
namespace S8S10.PortOrigin.NativeLamFanBodyRead

open NativeBalancedFanRead (rawMove rawRead action setStack)
open NativeRetainedFanNames (labelKey)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamIdentityRead (Key)
open NativeRelationalRead (Point Alignment Layer)
open NativeReadCorridorTransfer (Skip)
open FanContext (Context push)
open FanNativeWires (route)

variable {b : Bool}

/-- A finite certificate over old wiring and executable old fan choices.
Only the copied-binder leaf requires the request head to equal the selected
branch; retained fans follow their actual stack choices. This does not assert
that the original marker was never popped. No new wire, read result or owner-position equality is assumed. -/
inductive Body (r : RefState) (f : Frame) (b : Bool) : Endpoint → Context Key → Prop where
  | outer (wire : r.net.HasWire e (.port f.positiveId 1))
      (selected : ∃ tail, ctx (labelKey r f.negativeId .dupNeg) = b :: tail) : Body r f b e ctx
  | binder (live : (n,Tag.lam) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 1)) : Body r f b e ctx
  | lam (live : (n,Tag.lam) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 0)) (body : Body r f b (.port n 2) ctx) : Body r f b e ctx
  | app (live : (n,Tag.app) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 2))
      (fn : Body r f b (.port n 0) ctx) (arg : Body r f b (.port n 1) ctx) : Body r f b e ctx
  | lapp (live : (n,Tag.lapp) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 0))
      (fn : Body r f b (.port n 2) ctx) (arg : Body r f b (.port n 1) ctx) : Body r f b e ctx
  | dupNeg (live : (n,Tag.dupNeg) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n (c.toNat+1)))
      (body : Body r f b (.port n 0) (push (labelKey r n .dupNeg) c ctx)) : Body r f b e ctx
  | dupPos (live : (n,Tag.dupPos) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 0)) (top : ctx (labelKey r n .dupPos) = c :: tail)
      (body : Body r f b (.port n (c.toNat+1)) (setStack ctx (labelKey r n .dupPos) tail)) :
      Body r f b e ctx
  | empty (live : (n,Tag.dupPos) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 0)) (top : ctx (labelKey r n .dupPos) = []) : Body r f b e ctx

/-- Ordinary finite body trees remain certificates whenever the request
stack currently selects the chosen branch. -/
theorem Body.of_tree (tree : NativeLamBodyTreeRead.BodyTree r f e)
    (selected : ∃ tail, ctx (labelKey r f.negativeId .dupNeg) = b :: tail) : Body r f b e ctx := by
  induction tree with
  | outer wire => exact .outer wire selected
  | binder live hp hn wire => exact .binder live hp hn wire
  | lam live hp hn wire _ ih => exact .lam live hp hn wire ih
  | app live hp hn wire _ _ ih₁ ih₂ => exact .app live hp hn wire ih₁ ih₂
  | lapp live hp hn wire _ _ ih₁ ih₂ => exact .lapp live hp hn wire ih₁ ih₂

/-- An actual old same-key negative/positive pair restores the complete
context. In particular, the common key may equal the copy request key.
The premise concerns only old labels/keys, wires and the continued body. -/
theorem Body.same_key_pair {c : Bool}
    (negLive : (j,Tag.dupNeg) ∈ r.net.nodes) (jp : j ≠ f.positiveId) (jn : j ≠ f.negativeId)
    (posLive : (i,Tag.dupPos) ∈ r.net.nodes) (ip : i ≠ f.positiveId) (ineg : i ≠ f.negativeId)
    (entry : r.net.HasWire e (.port j (c.toNat+1)))
    (principal : r.net.HasWire (.port j 0) (.port i 0))
    (same : labelKey r i .dupPos = labelKey r j .dupNeg)
    (next : Body r f b (.port i (c.toNat+1)) ctx) : Body r f b e ctx := by
  apply Body.dupNeg negLive jp jn entry
  have top : push (labelKey r j .dupNeg) c ctx (labelKey r i .dupPos) =
      c :: ctx (labelKey r j .dupNeg) := by simp [push,same]
  apply Body.dupPos posLive ip ineg principal top
  have restore : setStack (push (labelKey r j .dupNeg) c ctx)
      (labelKey r i .dupPos) (ctx (labelKey r j .dupNeg)) = ctx := by
    funext key
    by_cases h : key = labelKey r j .dupNeg <;> simp [setStack,push,same,h]
  simpa only [restore] using next

/-- The common stack in the body arises from the old entrance fan and the
new body front, which both push the same actual request key and branch. -/
inductive Related (r : RefState) (f : Frame) (root : Endpoint) (b : Bool) :
    Point Key → Point Key → Prop where
  | entry (env : List Nat) (ctx : Context Key)
      (body : Body r f b (.port f.positiveId 2) (push (labelKey r f.negativeId .dupNeg) b ctx))
      (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env) :
      Related r f root b ⟨env,(root,ctx)⟩ ⟨env,(root,ctx)⟩
  | start (env : List Nat) (ctx : Context Key)
      (body : Body r f b (.port f.positiveId 2) (push (labelKey r f.negativeId .dupNeg) b ctx))
      (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env) :
      Related r f root b ⟨f.positiveId::env,(.port f.positiveId 2,push (labelKey r f.negativeId .dupNeg) b ctx)⟩
        ⟨(f.before.nextId+b.toNat)::env,(.port (f.before.nextId+b.toNat) 2,ctx)⟩
  | body (pref env : List Nat) (e e' : Endpoint) (ctx : Context Key)
      (body : Body r f b e ctx)
      (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
      (oldPrefix : f.positiveId ∉ pref) (newPrefix : f.before.nextId+b.toNat ∉ pref)
      (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env) :
      Related r f root b ⟨pref ++ f.positiveId::env,(e,ctx)⟩
        ⟨pref ++ (f.before.nextId+b.toNat)::env,(e',ctx)⟩

private theorem fresh_against (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (live : (n,tag) ∈ r.net.nodes) : f.before.nextId+b.toNat ≠ n := by
  have lt := r.net.lt_nextId_of_mem live
  rw [← (NativeLamCopyPorts.after_fire edge act).1] at lt
  omega

/-- One local layer of the conditional certificate. Surviving fans use
actual history-derived keys; their old stack choice determines both sides. -/
theorem body_layer (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy) (body : Body r f b e ctx)
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (oldPrefix : f.positiveId ∉ pref) (newPrefix : f.before.nextId+b.toNat ∉ pref)
    (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env) :
    ∃ n final, Skip (rawMove u.net (labelKey u)) n (e',ctx) final ∧
      Layer (rawMove r.net (labelKey r)) (rawMove u.net (labelKey u)) (Related r f root b)
        ⟨pref ++ f.positiveId::env,(e,ctx)⟩
        ⟨pref ++ (f.before.nextId+b.toNat)::env,final⟩ := by
  have wf := reference_compiled_wellFormed closed pre
  cases body with
  | outer wire selected =>
    obtain ⟨tail,top⟩ := selected
    let rest := setStack ctx (labelKey r f.negativeId .dupNeg) tail
    have restore : push (labelKey r f.negativeId .dupNeg) b rest = ctx :=
      NativeLamFanStack.push_setStack_of_cons top
    have mate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) wire
    have label := (NativeLamIdentityPorts.old_labels edge act wf).1
    have oldMove : rawMove r.net (labelKey r) e ctx = (.binder f.positiveId,ctx) := by
      simp only [rawMove,mate,label,Option.map_some]
      rfl
    have exit := NativeLamCopyLocalRead.binder_exit closed pre edge act
      (NativeLamChainPorts.old_binder_mate edge act wf wire transport) b rest
    rw [restore] at exit
    refine ⟨1,(.port (f.before.nextId+2) (b.toNat+1),rest),.next exit .nil,?_⟩
    exact .binder oldMove (NativeLamCopyLocalRead.selected_binder closed pre edge act b rest)
      (NativeLamChainEnvironment.chain_positions_eq oldPrefix newPrefix oldFresh newFresh rfl)
  | @binder n e ctx live hp hn wire =>
    have layers := NativeLamBodyTreePorts.retained_binder_layers edge act wf live wire transport hp hn
      (labelKey r) (labelKey u) ctx ctx
    exact ⟨0,(e',ctx),.nil,.binder layers.1 layers.2
      (NativeLamBodyTreeEnvironment.positions_replace_other hp (Ne.symm (fresh_against edge act live)))⟩
  | @lam n e ctx live hp hn wire body =>
    have layers := NativeLamChainPorts.retained_lam_layers edge act wf live wire transport hp hn
      (labelKey r) (labelKey u) ctx ctx
    refine ⟨0,(e',ctx),.nil,.lam layers.1 layers.2 ?_⟩
    exact .body (n::pref) env (.port n 2) (.port n 2) ctx body
      (NativeLamChainPorts.route_retained_body hp hn)
      (by simpa using And.intro (Ne.symm hp) oldPrefix)
      (by simpa using And.intro (fresh_against edge act live) newPrefix) oldFresh newFresh
  | @app n e ctx live hp hn wire fn arg =>
    have layers := NativeLamBodyTreePorts.retained_app_layers edge act wf live wire transport hp hn
      (labelKey r) (labelKey u) ctx ctx
    have routes := NativeLamBodyTreePorts.app_child_routes hp hn
    exact ⟨0,(e',ctx),.nil,.app layers.1 layers.2
      (.body pref env (.port n 0) (.port n 0) ctx fn routes.1 oldPrefix newPrefix oldFresh newFresh)
      (.body pref env (.port n 1) (.port n 1) ctx arg routes.2 oldPrefix newPrefix oldFresh newFresh)⟩
  | @lapp n e ctx live hp hn wire fn arg =>
    have layers := NativeLamBodyTreePorts.retained_lapp_layers edge act wf live wire transport hp hn
      (labelKey r) (labelKey u) ctx ctx
    have routes := NativeLamBodyTreePorts.lapp_child_routes hp hn
    exact ⟨0,(e',ctx),.nil,.app layers.1 layers.2
      (.body pref env (.port n 2) (.port n 2) ctx fn routes.1 oldPrefix newPrefix oldFresh newFresh)
      (.body pref env (.port n 1) (.port n 1) ctx arg routes.2 oldPrefix newPrefix oldFresh newFresh)⟩
  | @dupNeg n e c ctx live hp hn wire next =>
    have layers := NativeLamFanBodyPorts.retained_action_layers edge act wf live wire transport hp hn ctx
    have slot : NativeAnnCorridor.slot c = c.toNat+1 := by cases c <;> rfl
    have move := NativeAnnCorridor.enter (labelKey r n .dupNeg) c n ctx
    rw [slot] at move
    exact ⟨0,(e',ctx),.nil,.follow (layers.1.trans move) (layers.2.trans move)
      (.body pref env (.port n 0) (.port n 0) _ next
        (NativeLamChainPorts.route_retained_port hp hn 0) oldPrefix newPrefix oldFresh newFresh)⟩
  | @dupPos n e ctx c tail live hp hn wire top next =>
    have layers := NativeLamFanBodyPorts.retained_action_layers edge act wf live wire transport hp hn ctx
    have move : action (some (.dupPos,labelKey r n .dupPos)) n 0 ctx =
        (.follow (.port n (c.toNat+1)),setStack ctx (labelKey r n .dupPos) tail) := by
      simp only [action,top]
      cases c <;> rfl
    exact ⟨0,(e',ctx),.nil,.follow (layers.1.trans move) (layers.2.trans move)
      (.body pref env (.port n (c.toNat+1)) (.port n (c.toNat+1)) _ next
        (NativeLamChainPorts.route_retained_port hp hn _) oldPrefix newPrefix oldFresh newFresh)⟩
  | @empty n e ctx live hp hn wire top =>
    have layers := NativeLamFanBodyPorts.retained_action_layers edge act wf live wire transport hp hn ctx
    have move : action (some (.dupPos,labelKey r n .dupPos)) n 0 ctx = (.stuck,ctx) := by simp only [action,top]
    exact ⟨0,(e',ctx),.nil,.stuck (layers.1.trans move) (layers.2.trans move)⟩

/-- A real branch entrance and the finite old certificate instantiate the
existing two-sided relational reader interface. -/
theorem alignment (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (entry : r.net.HasWire root (.port f.negativeId (b.toNat+1)))
    (away : root.away f.positiveId f.negativeId) :
    Alignment (rawMove r.net (labelKey r)) (rawMove u.net (labelKey u)) (Related r f root b) := by
  have wf := reference_compiled_wellFormed closed pre
  intro p q pair
  cases pair with
  | entry env ctx body oldFresh newFresh =>
    have oldMate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) entry
    have labels := NativeLamIdentityPorts.old_labels edge act wf
    have slot : NativeAnnCorridor.slot b = b.toNat+1 := by cases b <;> rfl
    have enter : rawMove r.net (labelKey r) root ctx =
        (.follow (.port f.negativeId 0),push (labelKey r f.negativeId .dupNeg) b ctx) := by
      simpa only [rawMove,oldMate,labels.2,Option.map_some,slot] using
        NativeAnnCorridor.enter (labelKey r f.negativeId .dupNeg) b f.negativeId ctx
    have oldLam (c : Context Key) : rawMove r.net (labelKey r) (.port f.negativeId 0) c =
        (.abstraction f.positiveId,c) := by
      simp only [rawMove,NativeLamIdentityPorts.old_principal_mate edge act wf,labels.1,Option.map_some]
      rfl
    have newLam : rawMove u.net (labelKey u) root ctx = (.abstraction (f.before.nextId+b.toNat),ctx) := by
      simp only [rawMove,NativeLamIdentityPorts.branch_entry_mate edge act wf b entry away,
        (NativeLamCopyPorts.installed_labels edge act wf b).1,Option.map_some]
      rfl
    exact ⟨1,0,(.port f.negativeId 0,push (labelKey r f.negativeId .dupNeg) b ctx),
      (root,ctx),.next enter .nil,.nil,.lam (oldLam _) newLam (.start env ctx body oldFresh newFresh)⟩
  | start env ctx body oldFresh newFresh =>
    obtain ⟨n,final,skip,layer⟩ := body_layer (root := root) closed pre edge act body
      (NativeLamChainPorts.route_old_body f) (pref := []) (by simp) (by simp) oldFresh newFresh
    exact ⟨0,n+1,(.port f.positiveId 2,push (labelKey r f.negativeId .dupNeg) b ctx),final,.nil,
      .next (q := (.port (f.before.nextId+3) 0,push (labelKey r f.negativeId .dupNeg) b ctx))
        (NativeLamCopyLocalRead.body_enter closed pre edge act b ctx) skip,layer⟩
  | body pref env e e' ctx body transport oldPrefix newPrefix oldFresh newFresh =>
    obtain ⟨n,final,skip,layer⟩ := body_layer closed pre edge act body transport
      oldPrefix newPrefix oldFresh newFresh
    exact ⟨0,n,(e,ctx),final,.nil,skip,layer⟩

/-- Complete finite readability agrees for the selected branch, one common
incoming context and one common qualified outer environment. The finite
certificate is solely about the old graph and old executable stack choices. -/
theorem iff_readable (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (body : Body r f b (.port f.positiveId 2) (push (labelKey r f.negativeId .dupNeg) b ctx))
    (entry : r.net.HasWire root (.port f.negativeId (b.toNat+1)))
    (away : root.away f.positiveId f.negativeId)
    (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env) :
    (∃ fuel, rawRead r.net (labelKey r) fuel env ctx root = some term) ↔
      (∃ fuel, rawRead u.net (labelKey u) fuel env ctx root = some term) :=
  NativeRelationalRead.iff_readable (alignment closed pre edge act entry away)
    (.entry env ctx body oldFresh newFresh)

end S8S10.PortOrigin.NativeLamFanBodyRead
