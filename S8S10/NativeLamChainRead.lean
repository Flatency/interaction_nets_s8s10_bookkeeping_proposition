import S8S10.NativeLamChainPorts
import S8S10.NativeLamChainEnvironment
import S8S10.NativeLamIdentityRead

/-! Ordinary retained lambda bodies shared by the two freshly copied
lambdas. The old physical chain ends at the consumed lambda's binder. -/
namespace S8S10.PortOrigin.NativeLamChainRead

open NativeBalancedFanRead (rawMove rawRead)
open NativeRetainedFanNames (labelKey)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamIdentityRead (Key)
open NativeRelationalRead (Point Alignment Layer)
open NativeReadCorridorTransfer (Skip)
open FanContext (Context push)
open FanNativeWires (route)

variable {b : Bool}

/-- A finite geometric chain, with every intervening lambda an actual old
resident surviving this firing. No old or new reading is a field. -/
inductive BodyChain (r : RefState) (f : Frame) : Endpoint → List Nat → Prop where
  | done (wire : r.net.HasWire e (.port f.positiveId 1)) : BodyChain r f e []
  | lam (live : (n,Tag.lam) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 0)) (tail : BodyChain r f (.port n 2) rest) :
      BodyChain r f e (n :: rest)

/-- Add exactly n ordinary lambda layers. -/
def lams : Nat → Term → Term
  | 0,body => body
  | n+1,body => .lam (lams n body)

/-- Reading any finite old chain derives the exact terminal index from its
length and the already entered prefix. This is a structural chain induction,
not a second proof of the general Alignment reader theorem. -/
theorem BodyChain.old_read (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (walk : BodyChain r f e rest)
    (prefixAway : f.positiveId ∉ pref) (outerAway : f.positiveId ∉ env) (ctx : Context Key) :
    rawRead r.net (labelKey r) (rest.length+1) (pref ++ f.positiveId::env) ctx e =
      some (lams rest.length (.var (pref.length+rest.length))) := by
  induction walk generalizing pref with
  | @done oldE wire =>
    have mate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) wire
    have label := (NativeLamIdentityPorts.old_labels edge act wf).1
    have layer : rawMove r.net (labelKey r) oldE ctx = (.binder f.positiveId,ctx) := by
      simp only [rawMove,mate,label,Option.map_some]
      rfl
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,layer,
      NativeLamChainEnvironment.prefix_positions prefixAway outerAway,List.length_nil,Nat.add_zero,lams]
  | @lam n e rest live hp hn wire tail ih =>
    have mate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) wire
    have label := ReadbackSockets.label_of_mem (FanNativeWires.Regular.of_wellFormed wf) live
    have layer : rawMove r.net (labelKey r) e ctx = (.abstraction n,ctx) := by
      simp only [rawMove,mate,label,Option.map_some]
      rfl
    have next := ih (pref := n::pref) (by simpa using And.intro (Ne.symm hp) prefixAway)
    simp only [rawRead,List.length_cons,NativeBalancedFanRead.decode.eq_2,layer]
    simpa only [List.cons_append,List.length_cons,Nat.add_right_comm,lams] using
      congrArg (Option.map Term.lam) next

/-- A structural relation at the external entry, the copied body entrance,
or an ordinary chain cursor. The prefix records every retained lambda frame
already entered, in environment order. Only the new chain stack carries the
selected branch as a required top; the old stack may be arbitrary. -/
inductive Related (r : RefState) (f : Frame) (root : Endpoint) (b : Bool) :
    Point Key → Point Key → Prop where
  | entry (rest env env' : List Nat) (ctx ctx' : Context Key)
      (walk : BodyChain r f (.port f.positiveId 2) rest)
      (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env') :
      Related r f root b ⟨env,(root,ctx)⟩ ⟨env',(root,ctx')⟩
  | start (rest env env' : List Nat) (ctx ctx' : Context Key)
      (walk : BodyChain r f (.port f.positiveId 2) rest)
      (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env') :
      Related r f root b ⟨f.positiveId::env,(.port f.positiveId 2,ctx)⟩
        ⟨(f.before.nextId+b.toNat)::env',(.port (f.before.nextId+b.toNat) 2,ctx')⟩
  | chain (rest pref env env' : List Nat) (e e' : Endpoint) (ctx ctx' : Context Key)
      (walk : BodyChain r f e rest)
      (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
      (oldPrefix : f.positiveId ∉ pref) (newPrefix : f.before.nextId+b.toNat ∉ pref)
      (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env') :
      Related r f root b ⟨pref ++ f.positiveId::env,(e,ctx)⟩
        ⟨pref ++ (f.before.nextId+b.toNat)::env',
          (e',push (labelKey r f.negativeId .dupNeg) b ctx')⟩

/-- A local induction interface for any routed chain entrance, including a
non-root retained lambda body. The prefix records already entered frames. -/
theorem chain_layer (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (walk : BodyChain r f e rest)
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (oldPrefix : f.positiveId ∉ pref) (newPrefix : f.before.nextId+b.toNat ∉ pref)
    (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env')
    (ctx ctx' : Context Key) :
    ∃ n final, Skip (rawMove u.net (labelKey u)) n
      (e',push (labelKey r f.negativeId .dupNeg) b ctx') final ∧
      Layer (rawMove r.net (labelKey r)) (rawMove u.net (labelKey u)) (Related r f root b)
        ⟨pref ++ f.positiveId::env,(e,ctx)⟩
        ⟨pref ++ (f.before.nextId+b.toNat)::env',final⟩ := by
  have wf := reference_compiled_wellFormed closed pre
  cases walk with
  | done wire =>
    have oldMate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) wire
    have oldLabel := (NativeLamIdentityPorts.old_labels edge act wf).1
    have oldMove : rawMove r.net (labelKey r) e ctx = (.binder f.positiveId,ctx) := by
      simp only [rawMove,oldMate,oldLabel,Option.map_some]
      rfl
    have exit := NativeLamCopyLocalRead.binder_exit closed pre edge act
      (NativeLamChainPorts.old_binder_mate edge act wf wire transport) b ctx'
    refine ⟨1,(.port (f.before.nextId+2) (b.toNat+1),ctx'),.next exit .nil,?_⟩
    exact .binder oldMove (NativeLamCopyLocalRead.selected_binder closed pre edge act b ctx')
      (NativeLamChainEnvironment.chain_positions_eq oldPrefix newPrefix oldFresh newFresh rfl)
  | @lam n oldE rest live hp hn wire tail =>
    have layers := NativeLamChainPorts.retained_lam_layers edge act wf live wire transport hp hn
      (labelKey r) (labelKey u) ctx (push (labelKey r f.negativeId .dupNeg) b ctx')
    have fresh : f.before.nextId+b.toNat ≠ n := by
      have lt := r.net.lt_nextId_of_mem live
      rw [← (NativeLamCopyPorts.after_fire edge act).1] at lt
      omega
    refine ⟨0,(e',push (labelKey r f.negativeId .dupNeg) b ctx'),.nil,?_⟩
    exact .lam layers.1 layers.2
      (.chain rest (n::pref) env env' (.port n 2) (.port n 2) ctx ctx' tail
        (NativeLamChainPorts.route_retained_body hp hn)
        (by simpa using And.intro (Ne.symm hp) oldPrefix)
        (by simpa using And.intro fresh newPrefix) oldFresh newFresh)

/-- Any finite chain of ordinary retained lambda bodies admits an actual
relational alignment. At each shared lambda both sides enter the same body;
at the terminal binder its index is derived from the traversed prefix. -/
theorem alignment (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (entry : r.net.HasWire root (.port f.negativeId (b.toNat+1)))
    (away : root.away f.positiveId f.negativeId) :
    Alignment (rawMove r.net (labelKey r)) (rawMove u.net (labelKey u)) (Related r f root b) := by
  have wf := reference_compiled_wellFormed closed pre
  intro p q pair
  cases pair with
  | entry rest env env' ctx ctx' walk oldFresh newFresh =>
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
    exact .lam (oldLam _) newLam (.start rest env env' _ ctx' walk oldFresh newFresh)
  | start rest env env' ctx ctx' walk oldFresh newFresh =>
    obtain ⟨n,final,skip,layer⟩ := chain_layer (root := root) closed pre edge act walk
      (NativeLamChainPorts.route_old_body f) (pref := []) (by simp) (by simp) oldFresh newFresh ctx ctx'
    exact ⟨0,n+1,(.port f.positiveId 2,ctx),final,.nil,
      .next (q := (.port (f.before.nextId+3) 0,push (labelKey r f.negativeId .dupNeg) b ctx'))
        (NativeLamCopyLocalRead.body_enter closed pre edge act b ctx') skip,layer⟩
  | chain rest pref env env' e e' ctx ctx' walk transport oldPrefix newPrefix oldFresh newFresh =>
    obtain ⟨n,final,skip,layer⟩ := chain_layer closed pre edge act walk transport
      oldPrefix newPrefix oldFresh newFresh ctx ctx'
    exact ⟨0,n,(e,ctx),final,.nil,skip,layer⟩

/-- The same finite retained lambda chain may be shared by both copied
branches. Complete branch-entry readback transfers at arbitrary finite
length, for independent stacks and fresh selected owners in the outer envs. -/
theorem iff_readable (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (walk : BodyChain r f (.port f.positiveId 2) rest)
    (entry : r.net.HasWire root (.port f.negativeId (b.toNat+1)))
    (away : root.away f.positiveId f.negativeId)
    (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env')
    (ctx ctx' : Context Key) :
    (∃ fuel, rawRead r.net (labelKey r) fuel env ctx root = some term) ↔
      (∃ fuel, rawRead u.net (labelKey u) fuel env' ctx' root = some term) :=
  NativeRelationalRead.iff_readable (alignment closed pre edge act entry away)
    (.entry rest env env' ctx ctx' walk oldFresh newFresh)

end S8S10.PortOrigin.NativeLamChainRead
