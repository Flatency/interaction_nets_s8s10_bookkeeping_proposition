import S8S10.NativeLamBodyTreePorts
import S8S10.NativeLamBodyTreeEnvironment
import S8S10.NativeLamChainRead

/-! Finite ordinary lambda/application bodies shared after an actual LAM
copy. Leaves may read the copied outer binder or a retained lambda binder. -/
namespace S8S10.PortOrigin.NativeLamBodyTreeRead

open NativeBalancedFanRead (rawMove rawRead)
open NativeRetainedFanNames (labelKey)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamIdentityRead (Key)
open NativeRelationalRead (Point Alignment Layer)
open NativeReadCorridorTransfer (Skip)
open FanContext (Context push)
open FanNativeWires (route)

variable {b : Bool}

/-- A finite tree of actual old syntax wires. No read results, new wires,
positions equalities or global scope certification are constructor fields. -/
inductive BodyTree (r : RefState) (f : Frame) : Endpoint → Prop where
  | outer (wire : r.net.HasWire e (.port f.positiveId 1)) : BodyTree r f e
  | binder (live : (n,Tag.lam) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 1)) : BodyTree r f e
  | lam (live : (n,Tag.lam) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 0)) (body : BodyTree r f (.port n 2)) : BodyTree r f e
  | app (live : (n,Tag.app) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 2))
      (fn : BodyTree r f (.port n 0)) (arg : BodyTree r f (.port n 1)) : BodyTree r f e
  | lapp (live : (n,Tag.lapp) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 0))
      (fn : BodyTree r f (.port n 2)) (arg : BodyTree r f (.port n 1)) : BodyTree r f e

/-- Every previously certified ordinary lambda chain is a body tree. -/
theorem BodyTree.of_chain (walk : NativeLamChainRead.BodyChain r f e rest) : BodyTree r f e := by
  induction walk with
  | done wire => exact .outer wire
  | lam live hp hn wire _ ih => exact .lam live hp hn wire ih

/-- From the entry case, the common prefix records the synchronously
traversed retained lambda frames. Both application children inherit the same incoming stack, as the reader does;
no output stack from the function is passed into the argument. -/
inductive Related (r : RefState) (f : Frame) (root : Endpoint) (b : Bool) :
    Point Key → Point Key → Prop where
  | entry (env : List Nat) (ctx ctx' : Context Key)
      (tree : BodyTree r f (.port f.positiveId 2))
      (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env) :
      Related r f root b ⟨env,(root,ctx)⟩ ⟨env,(root,ctx')⟩
  | start (env : List Nat) (ctx ctx' : Context Key)
      (tree : BodyTree r f (.port f.positiveId 2))
      (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env) :
      Related r f root b ⟨f.positiveId::env,(.port f.positiveId 2,ctx)⟩
        ⟨(f.before.nextId+b.toNat)::env,(.port (f.before.nextId+b.toNat) 2,ctx')⟩
  | tree (pref env : List Nat) (e e' : Endpoint) (ctx ctx' : Context Key)
      (body : BodyTree r f e)
      (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
      (oldPrefix : f.positiveId ∉ pref) (newPrefix : f.before.nextId+b.toNat ∉ pref)
      (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env) :
      Related r f root b ⟨pref ++ f.positiveId::env,(e,ctx)⟩
        ⟨pref ++ (f.before.nextId+b.toNat)::env,
          (e',push (labelKey r f.negativeId .dupNeg) b ctx')⟩

private theorem fresh_against (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (live : (n,tag) ∈ r.net.nodes) : f.before.nextId+b.toNat ≠ n := by
  have lt := r.net.lt_nextId_of_mem live
  rw [← (NativeLamCopyPorts.after_fire edge act).1] at lt
  omega

/-- Local syntax alignment for any routed tree cursor. The retained-binder
case derives position equality by replacing an unrelated outer frame; the
copied-binder case derives the index from the shared prefix length. -/
theorem tree_layer (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy) (tree : BodyTree r f e)
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (oldPrefix : f.positiveId ∉ pref) (newPrefix : f.before.nextId+b.toNat ∉ pref)
    (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env)
    (ctx ctx' : Context Key) :
    ∃ n final, Skip (rawMove u.net (labelKey u)) n
      (e',push (labelKey r f.negativeId .dupNeg) b ctx') final ∧
      Layer (rawMove r.net (labelKey r)) (rawMove u.net (labelKey u)) (Related r f root b)
        ⟨pref ++ f.positiveId::env,(e,ctx)⟩
        ⟨pref ++ (f.before.nextId+b.toNat)::env,final⟩ := by
  have wf := reference_compiled_wellFormed closed pre
  cases tree with
  | outer wire =>
    have mate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) wire
    have label := (NativeLamIdentityPorts.old_labels edge act wf).1
    have oldMove : rawMove r.net (labelKey r) e ctx = (.binder f.positiveId,ctx) := by
      simp only [rawMove,mate,label,Option.map_some]
      rfl
    have exit := NativeLamCopyLocalRead.binder_exit closed pre edge act
      (NativeLamChainPorts.old_binder_mate edge act wf wire transport) b ctx'
    refine ⟨1,(.port (f.before.nextId+2) (b.toNat+1),ctx'),.next exit .nil,?_⟩
    exact .binder oldMove (NativeLamCopyLocalRead.selected_binder closed pre edge act b ctx')
      (NativeLamChainEnvironment.chain_positions_eq oldPrefix newPrefix oldFresh newFresh rfl)
  | @binder n e live hp hn wire =>
    have layers := NativeLamBodyTreePorts.retained_binder_layers edge act wf live wire transport hp hn
      (labelKey r) (labelKey u) ctx (push (labelKey r f.negativeId .dupNeg) b ctx')
    refine ⟨0,(e',push (labelKey r f.negativeId .dupNeg) b ctx'),.nil,?_⟩
    exact .binder layers.1 layers.2
      (NativeLamBodyTreeEnvironment.positions_replace_other hp (Ne.symm (fresh_against edge act live)))
  | @lam n e live hp hn wire body =>
    have layers := NativeLamChainPorts.retained_lam_layers edge act wf live wire transport hp hn
      (labelKey r) (labelKey u) ctx (push (labelKey r f.negativeId .dupNeg) b ctx')
    refine ⟨0,(e',push (labelKey r f.negativeId .dupNeg) b ctx'),.nil,?_⟩
    exact .lam layers.1 layers.2
      (.tree (n::pref) env (.port n 2) (.port n 2) ctx ctx' body
        (NativeLamChainPorts.route_retained_body hp hn)
        (by simpa using And.intro (Ne.symm hp) oldPrefix)
        (by simpa using And.intro (fresh_against edge act live) newPrefix) oldFresh newFresh)
  | @app n e live hp hn wire fn arg =>
    have layers := NativeLamBodyTreePorts.retained_app_layers edge act wf live wire transport hp hn
      (labelKey r) (labelKey u) ctx (push (labelKey r f.negativeId .dupNeg) b ctx')
    have routes := NativeLamBodyTreePorts.app_child_routes hp hn
    refine ⟨0,(e',push (labelKey r f.negativeId .dupNeg) b ctx'),.nil,?_⟩
    exact .app layers.1 layers.2
      (.tree pref env (.port n 0) (.port n 0) ctx ctx' fn routes.1 oldPrefix newPrefix oldFresh newFresh)
      (.tree pref env (.port n 1) (.port n 1) ctx ctx' arg routes.2 oldPrefix newPrefix oldFresh newFresh)
  | @lapp n e live hp hn wire fn arg =>
    have layers := NativeLamBodyTreePorts.retained_lapp_layers edge act wf live wire transport hp hn
      (labelKey r) (labelKey u) ctx (push (labelKey r f.negativeId .dupNeg) b ctx')
    have routes := NativeLamBodyTreePorts.lapp_child_routes hp hn
    refine ⟨0,(e',push (labelKey r f.negativeId .dupNeg) b ctx'),.nil,?_⟩
    exact .app layers.1 layers.2
      (.tree pref env (.port n 2) (.port n 2) ctx ctx' fn routes.1 oldPrefix newPrefix oldFresh newFresh)
      (.tree pref env (.port n 1) (.port n 1) ctx ctx' arg routes.2 oldPrefix newPrefix oldFresh newFresh)

/-- Finite ordinary shared bodies align directly; the general recursive
reader transfer is the existing NativeRelationalRead theorem. -/
theorem alignment (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (entry : r.net.HasWire root (.port f.negativeId (b.toNat+1)))
    (away : root.away f.positiveId f.negativeId) :
    Alignment (rawMove r.net (labelKey r)) (rawMove u.net (labelKey u)) (Related r f root b) := by
  have wf := reference_compiled_wellFormed closed pre
  intro p q pair
  cases pair with
  | entry env ctx ctx' tree oldFresh newFresh =>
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
    have newLam : rawMove u.net (labelKey u) root ctx' = (.abstraction (f.before.nextId+b.toNat),ctx') := by
      simp only [rawMove,NativeLamIdentityPorts.branch_entry_mate edge act wf b entry away,
        (NativeLamCopyPorts.installed_labels edge act wf b).1,Option.map_some]
      rfl
    refine ⟨1,0,(.port f.negativeId 0,push (labelKey r f.negativeId .dupNeg) b ctx),
      (root,ctx'),.next enter .nil,.nil,?_⟩
    exact .lam (oldLam _) newLam (.start env _ ctx' tree oldFresh newFresh)
  | start env ctx ctx' tree oldFresh newFresh =>
    obtain ⟨n,final,skip,layer⟩ := tree_layer (root := root) closed pre edge act tree
      (NativeLamChainPorts.route_old_body f) (pref := []) (by simp) (by simp) oldFresh newFresh ctx ctx'
    exact ⟨0,n+1,(.port f.positiveId 2,ctx),final,.nil,
      .next (q := (.port (f.before.nextId+3) 0,push (labelKey r f.negativeId .dupNeg) b ctx'))
        (NativeLamCopyLocalRead.body_enter closed pre edge act b ctx') skip,layer⟩
  | tree pref env e e' ctx ctx' body transport oldPrefix newPrefix oldFresh newFresh =>
    obtain ⟨n,final,skip,layer⟩ := tree_layer closed pre edge act body transport
      oldPrefix newPrefix oldFresh newFresh ctx ctx'
    exact ⟨0,n,(e,ctx),final,.nil,skip,layer⟩

/-- Complete finite readback equivalence from the selected copying branch.
The common outer environment excludes both selected outer owners; it need
not have unique retained-owner entries, since lookup failure is preserved too. -/
theorem iff_readable (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (tree : BodyTree r f (.port f.positiveId 2))
    (entry : r.net.HasWire root (.port f.negativeId (b.toNat+1)))
    (away : root.away f.positiveId f.negativeId)
    (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env)
    (ctx ctx' : Context Key) :
    (∃ fuel, rawRead r.net (labelKey r) fuel env ctx root = some term) ↔
      (∃ fuel, rawRead u.net (labelKey u) fuel env ctx' root = some term) :=
  NativeRelationalRead.iff_readable (alignment closed pre edge act entry away)
    (.entry env ctx ctx' tree oldFresh newFresh)

end S8S10.PortOrigin.NativeLamBodyTreeRead
