import S8S10.FanNativeWires
import S8S10.NativeKeyedFanControl
import S8S10.NativeAnnLayerAdapter
import S8S10.NativeKeyedSkeletonTransport

namespace S8S10.PortOrigin.NativeKeyedAppCopy
open FanNativeWires (Regular Grid route)
open ContractPolarity (AtSign)
open NativeAnnEntryGeometry (wire_exists wire_flip)
open NativeAnnRetainedLayer (RetainedKeys Survivor action_children)
open NativeBalancedFanRead (rawMove rawRead action setStack)
open NativeReadCorridorTransfer (Children mono)
open FanContext (push)

def patch : Net Tag := (nativeRhs false .dupPos .app).getD default
theorem native_patch (bit : Bool) : nativeRhs bit .dupPos .app = some patch := by cases bit <;> rfl
abbrev output (g : Net Tag) (p n : Nat) := contract nativeSignature g p n .dupPos .app patch
abbrev routed (g : Net Tag) (p n : Nat) := route .dupPos p n g.nextId

theorem patch_shape : patch =
    ⟨[(0,Tag.app),(1,Tag.app),(2,Tag.dupNeg),(3,Tag.dupPos)],
     [(.pin 0,.port 0 0),(.pin 1,.port 1 0),(.pin 2,.port 2 0),(.pin 3,.port 3 0),
      (.port 0 1,.port 2 1),(.port 0 2,.port 3 1),
      (.port 1 1,.port 2 2),(.port 1 2,.port 3 2)]⟩ := rfl

/-- Reuse actual four-port surgery by relabelling APP to DUP- solely for
the existing wire theorem. Both have arity two and the actual patches have
identical wires; the semantic proof below uses the real APP/front labels. -/
theorem wires (reg : Regular g) (cut : ActiveAt nativeSignature g p n .dupPos .app) (u v : Endpoint) :
    (output g p n).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ routed g p n e = some u ∧ routed g p n d = some v) ∨ Grid g.nextId u v := by
  let mark : Tag → Tag := fun t => if t = .app then .dupNeg else t
  have next : (g.mapLabels mark).nextId = g.nextId := by
    clear reg cut
    obtain ⟨ns,ws⟩ := g
    induction ns with
    | nil => rfl
    | cons a ns ih => exact congrArg (max (a.1+1)) ih
  have node {i t} (h : (i,t) ∈ g.nodes) : (i,mark t) ∈ (g.mapLabels mark).nodes :=
    List.mem_map_of_mem (f := fun (j,k) => (j,mark k)) h
  have marked : Regular (g.mapLabels mark) := by
    refine ⟨by simpa only [Net.mapLabels,List.map_map,Function.comp_def] using reg.nodes,reg.unique,?_⟩
    intro i k hit
    obtain ⟨t,m,le⟩ := reg.declared hit
    exact ⟨mark t,node m,by cases t <;> exact le⟩
  have active : ActiveAt nativeSignature (g.mapLabels mark) p n .dupPos .dupNeg :=
    ⟨cut.1,node cut.2.1,node cut.2.2.1,rfl,rfl,cut.2.2.2.2.2⟩
  let other := (nativeRhs false .dupPos .dupNeg).getD default
  have old := FanNativeWires.wire_iff marked active (.inl rfl) (rhs := other) rfl u v
  have eq : (contract nativeSignature (g.mapLabels mark) p n .dupPos .dupNeg other).wires =
      (output g p n).wires := by simp only [output,contract,next]; rfl
  change (_ ∈ _ ∨ _ ∈ _) ↔ _ at old
  rw [eq,next] at old
  exact old

private theorem move (reg : Regular g) (cut : ActiveAt nativeSignature g p n .dupPos .app)
    (w : g.HasWire e d) (first : routed g p n e = some u) (second : routed g p n d = some v) :
    (output g p n).HasWire u v := (wires reg cut _ _).mpr (.inl ⟨e,d,w,first,second⟩)
private theorem copy_node (g : Net Tag) (p n : Nat) (b : Bool) :
    (g.nextId+b.toNat,Tag.app) ∈ (output g p n).nodes := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(b.toNat,Tag.app),by cases b <;> decide,rfl⟩
private theorem front_node (g : Net Tag) (p n : Nat) (j : Bool) :
    (g.nextId+(2+j.toNat),if j then Tag.dupPos else Tag.dupNeg) ∈ (output g p n).nodes := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(2+j.toNat,if j then Tag.dupPos else Tag.dupNeg),by cases j <;> decide,rfl⟩
private theorem grid_wire (reg : Regular g) (cut : ActiveAt nativeSignature g p n .dupPos .app) (b j : Bool) :
    (output g p n).HasWire (.port (g.nextId+b.toNat) (j.toNat+1))
      (.port (g.nextId+(2+j.toNat)) (b.toNat+1)) :=
  (wires reg cut _ _).mpr (.inr ⟨b.toNat,j.toNat,by cases b <;> decide,
    by cases j <;> decide,.inl ⟨rfl,rfl⟩⟩)
private theorem unchanged (away : e.away p n) : routed g p n e = some e := by
  cases e with
  | pin => rfl
  | port i k => simp [routed,route,away.1,away.2]
private theorem arm_route (b : Bool) :
    routed g p n (.port p (b.toNat+1)) = some (.port (g.nextId+b.toNat) 0) := by
  cases b <;> simp [routed,route]
private theorem arg_route (ne : p ≠ n) :
    routed g p n (.port n 1) = some (.port (g.nextId+2) 0) := by simp [routed,route,Ne.symm ne]
private theorem result_route (ne : p ≠ n) :
    routed g p n (.port n 2) = some (.port (g.nextId+3) 0) := by simp [routed,route,Ne.symm ne]
private theorem layer [DecidableEq K] (key : Nat → Tag → K)
    (reg : Regular g) (w : g.HasWire e (.port i k)) (node : (i,t) ∈ g.nodes) :
    rawMove g key e ctx = action (some (t,key i t)) i k ctx := by
  simp only [rawMove,ReadbackSockets.mate_of_wire reg w,ReadbackSockets.label_of_mem reg node,Option.map_some]

/-- Pop followed by push restores the entire context, not just its top. -/
theorem restore [DecidableEq K] {ctx : FanContext.Context K} {key : K} (top : ctx key = b :: tail) :
    push key b (setStack ctx key tail) = ctx := by
  funext k
  by_cases eq : k = key
  · subst k; simp [push,setStack,top]
  · simp [push,setStack,eq]

/-- Actual four local layers. The result front chooses b once, while the
argument front restores b before continuing into the original argument.
The old/new continuation reads may subsequently reenter with other stacks. -/
theorem app_layers [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (cut : ActiveAt nativeSignature g p n .dupPos .app)
    (negKey : key (g.nextId+2) .dupNeg = oldKey p .dupPos)
    (posKey : key (g.nextId+3) .dupPos = oldKey p .dupPos)
    (w : g.HasWire e (.port n 2)) (transport : routed g p n e = some z)
    (b : Bool) (ctx : FanContext.Context K) :
    rawMove g oldKey e (push (oldKey p .dupPos) b ctx) =
      (.application (.port n 0) (.port n 1),push (oldKey p .dupPos) b ctx) ∧
    rawMove g oldKey (.port n 0) (push (oldKey p .dupPos) b ctx) =
      (.follow (.port p (if b then 2 else 1)),ctx) ∧
    rawMove (output g p n) key z (push (oldKey p .dupPos) b ctx) =
      (.follow (.port (g.nextId+3) (if b then 2 else 1)),ctx) ∧
    rawMove (output g p n) key (.port (g.nextId+3) (if b then 2 else 1)) ctx =
      (.application (.port (g.nextId+b.toNat) 0) (.port (g.nextId+b.toNat) 1),ctx) ∧
    rawMove (output g p n) key (.port (g.nextId+b.toNat) 1) ctx =
      (.follow (.port (g.nextId+2) 0),push (oldKey p .dupPos) b ctx) := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (native_patch false)))
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [layer oldKey reg w cut.2.2.1]; rfl
  · rw [layer oldKey reg cut.2.2.2.2.2.symm cut.2.1]
    exact NativeAnnCorridor.exit _ b _ ctx
  · have born : (g.nextId+3,Tag.dupPos) ∈ (output g p n).nodes := front_node g p n true
    rw [layer key after (move reg cut w transport (result_route cut.1)) born,posKey]
    exact NativeAnnCorridor.exit _ b _ ctx
  · have grid := (grid_wire reg cut b true).symm
    have lay := layer key after grid (copy_node g p n b) (ctx := ctx)
    cases b <;> exact lay
  · have grid : (output g p n).HasWire (.port (g.nextId+b.toNat) 1) (.port (g.nextId+2) (b.toNat+1)) :=
      grid_wire reg cut b false
    have born : (g.nextId+2,Tag.dupNeg) ∈ (output g p n).nodes := front_node g p n false
    rw [layer key after grid born,negKey]
    cases b <;> rfl

/-- At the actual result entrance, the replacement inspects the new
positive front before showing a copied APP. -/
theorem result_move [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (cut : ActiveAt nativeSignature g p n .dupPos .app)
    (posKey : key (g.nextId+3) .dupPos = oldKey p .dupPos)
    (wire : g.HasWire e (.port n 2)) (transport : routed g p n e = some z)
    (ctx : FanContext.Context K) :
    rawMove (output g p n) key z ctx =
      action (some (.dupPos,oldKey p .dupPos)) (g.nextId+3) 0 ctx := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (native_patch false)))
  have born : (g.nextId+3,Tag.dupPos) ∈ (output g p n).nodes := front_node g p n true
  rw [layer key after (move reg cut wire transport (result_route cut.1)) born,posKey]

/-- Precisely the requested head bit enables that copy. The stack at
the later APP inspection is the original stack after this pop. -/
theorem result_branch_iff [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (cut : ActiveAt nativeSignature g p n .dupPos .app)
    (posKey : key (g.nextId+3) .dupPos = oldKey p .dupPos)
    (wire : g.HasWire e (.port n 2)) (transport : routed g p n e = some z)
    (b : Bool) :
    rawMove (output g p n) key z ctx = (.follow (.port (g.nextId+3) (if b then 2 else 1)),out) ↔
      ∃ tail, ctx (oldKey p .dupPos) = b :: tail ∧ out = setStack ctx (oldKey p .dupPos) tail := by
  rw [result_move wf cut posKey wire transport]
  cases top : ctx (oldKey p .dupPos) with
  | nil => simp [action,top]
  | cons c tail => cases c <;> cases b <;> simp [action,top,eq_comm]

open NativeKeyedSkeletonTransport (SocketVisit)
open DemandSkeletonRead (socket)

/-- One actual guarded cut across eager APP copying. The original
APP sees the incoming context, the copied APP sees it after the pop.
No condition is placed on reads of either child. -/
theorem result_visits [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (cut : ActiveAt nativeSignature g p n .dupPos .app)
    (posKey : key (g.nextId+3) .dupPos = oldKey p .dupPos)
    (wire : g.HasWire e (.port n 2)) (transport : routed g p n e = some z)
    (top : ctx (oldKey p .dupPos) = b :: tail) :
    SocketVisit g oldKey (e,ctx) [] [] (.port n 2) ctx ∧
    SocketVisit (output g p n) key (z,ctx) [] [] (.port (g.nextId+b.toNat) 2)
      (setStack ctx (oldKey p .dupPos) tail) := by
  have guard := (result_branch_iff wf cut posKey wire transport b).mpr ⟨tail,top,rfl⟩
  have found : SocketVisit (output g p n) key
      (.port (g.nextId+3) (if b then 2 else 1),setStack ctx (oldKey p .dupPos) tail) [] []
      (socket .app (g.nextId+b.toNat) 2) (setStack ctx (oldKey p .dupPos) tail) := by
    apply SocketVisit.here (copy_node g p n b) rfl
    have grid := (grid_wire (Regular.of_wellFormed wf) cut b true).symm
    cases b <;> exact grid
  exact ⟨SocketVisit.here cut.2.2.1 rfl wire, .step guard .follow found⟩

private theorem wire_of_stuck [DecidableEq K] {key : Nat → Tag → K}
    (seen : SocketVisit g key cur path frames dest out)
    (stuck : rawMove g key cur.1 cur.2 = (.stuck,cur.2)) :
    g.HasWire cur.1 dest := by
  cases seen with
  | here _ _ wire => exact wire
  | step mv child _ =>
    rw [stuck] at mv
    cases mv
    cases child

/-- With no branch bit, no partial visit from the result entrance can
reach either copied APP, regardless of syntax address or fuel. The
reader may inspect the new positive front itself, where it is stuck. -/
theorem result_empty_no_copy_visit [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (cut : ActiveAt nativeSignature g p n .dupPos .app)
    (posKey : key (g.nextId+3) .dupPos = oldKey p .dupPos)
    (wire : g.HasWire e (.port n 2)) (transport : routed g p n e = some z)
    (empty : ctx (oldKey p .dupPos) = []) (b : Bool) :
    ¬ SocketVisit (output g p n) key (z,ctx) path frames (.port (g.nextId+b.toNat) 2) out := by
  intro seen
  have stuck := result_move wf cut posKey wire transport ctx
  simp only [action,empty] at stuck
  have impossible := wire_of_stuck seen stuck
  have actual := move (Regular.of_wellFormed wf) cut wire transport (result_route cut.1)
  have after := Regular.of_wellFormed (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (native_patch false)))
  have same := Option.some.inj ((ReadbackSockets.mate_of_wire after impossible).symm.trans
    (ReadbackSockets.mate_of_wire after actual))
  cases (Endpoint.port.inj same).2

/-- The two child entrances at this cut are asymmetric. The new eager
function child already has the popped stack; only the argument fork
must restore the head bit before the retained continuation. -/
theorem result_children [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (cut : ActiveAt nativeSignature g p n .dupPos .app)
    (negKey : key (g.nextId+2) .dupNeg = oldKey p .dupPos)
    (posKey : key (g.nextId+3) .dupPos = oldKey p .dupPos)
    (wire : g.HasWire e (.port n 2)) (transport : routed g p n e = some z)
    (top : ctx (oldKey p .dupPos) = b :: tail) :
    let inner := setStack ctx (oldKey p .dupPos) tail
    rawMove g oldKey (.port n 0) ctx = (.follow (.port p (if b then 2 else 1)),inner) ∧
    routed g p n (.port p (if b then 2 else 1)) = some (.port (g.nextId+b.toNat) 0) ∧
    rawMove (output g p n) key (.port (g.nextId+b.toNat) 1) inner =
      (.follow (.port (g.nextId+2) 0),ctx) ∧
    routed g p n (.port n 1) = some (.port (g.nextId+2) 0) := by
  dsimp only
  have restore_ := restore top
  obtain ⟨_,oldFn,_,_,newArg⟩ := app_layers wf cut negKey posKey wire transport b
    (setStack ctx (oldKey p .dupPos) tail)
  rw [restore_] at oldFn newArg
  exact ⟨oldFn,by cases b; exact arm_route false; exact arm_route true,newArg,arg_route cut.1⟩

private abbrev Reads (m : NativeReadCorridorTransfer.Move K) (env : List Nat)
    (ctx : FanContext.Context K) (e : Endpoint) (t : Term) :=
  ∃ k, NativeBalancedFanRead.decode m k env ctx e = some t

private theorem follow_read (layer : m e ctx = (.follow q,next))
    (hit : Reads m env next q t) : Reads m env ctx e t := by
  obtain ⟨k,hit⟩ := hit
  exact ⟨k+1,by simpa only [NativeBalancedFanRead.decode.eq_2,layer] using hit⟩

private theorem app_read (layer : m e ctx = (.application f a,next))
    (fn : Reads m env next f u) (arg : Reads m env next a v) : Reads m env ctx e (.app u v) := by
  obtain ⟨k,hk⟩ := fn
  obtain ⟨l,hl⟩ := arg
  have hf := mono hk (Nat.le_max_left k l)
  have ha := mono hl (Nat.le_max_right k l)
  exact ⟨max k l+1,by simp only [NativeBalancedFanRead.decode.eq_2,layer,hf,ha,Option.bind_some,Option.map_some]⟩

/-- Pure one-layer lifting, instantiated only with induction hypotheses
on strictly smaller finite reads. -/
private theorem layer_transfer (old : m e ctx = (v,next)) (new : m' e' ctx = (v,next))
    (children : Children P v)
    (ih : ∀ {q env ctx t}, P q → NativeBalancedFanRead.decode m k env ctx q = some t → Reads m' env ctx q t)
    (hit : NativeBalancedFanRead.decode m (k+1) env ctx e = some t) : Reads m' env ctx e' t := by
  cases v <;> simp only [NativeBalancedFanRead.decode.eq_2,old] at hit
  case stuck => contradiction
  case binder n => exact ⟨1,by simpa only [NativeBalancedFanRead.decode.eq_2,new] using hit⟩
  case abstraction n =>
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨l,hl⟩ := ih children hb
    exact ⟨l+1,by simp only [NativeBalancedFanRead.decode.eq_2,new,hl,Option.map_some]⟩
  case application f a =>
    obtain ⟨u,hu,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp rest
    exact app_read new (ih children.1 hu) (ih children.2 hv)
  case follow q => exact follow_read new (ih children hit)

/-- Forward transport for every finite successful old read; it does not
assume a fixed branch or prohibit revisiting physical nodes. -/
theorem forward [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (cut : ActiveAt nativeSignature g p n .dupPos .app)
    (keys : RetainedKeys g p n oldKey key)
    (negKey : key (g.nextId+2) .dupNeg = oldKey p .dupPos)
    (posKey : key (g.nextId+3) .dupPos = oldKey p .dupPos)
    (valid : AtSign nativeSignature bd g e .neg) (transport : routed g p n e = some z)
    (hit : rawRead g oldKey fuel env ctx e = some t) :
    ∃ k, rawRead (output g p n) key k env ctx z = some t := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (native_patch false)))
  induction fuel using Nat.strongRecOn generalizing env ctx e z t with
  | ind fuel ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      obtain ⟨target,w⟩ := wire_exists wf valid
      have positive := wire_flip wf valid w
      cases target with
      | pin i =>
        have oldMate := ReadbackSockets.mate_of_wire reg w
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,oldMate] at hit
        contradiction
      | port i slot =>
        obtain ⟨tag,node,decl⟩ := positive
        by_cases obj : i = p
        · subst i
          obtain rfl := reg.tag_eq node cut.2.1
          have zero : slot = 0 := by
            cases slot with
            | zero => rfl
            | succ slot => cases slot with
              | zero => contradiction
              | succ slot => cases slot <;> simp [nativeSignature,Tag.aux,Polarity.flip] at decl
          subst slot
          have eq := Option.some.inj ((ReadbackSockets.mate_of_wire reg w.symm).symm.trans
            (ReadbackSockets.mate_of_wire reg cut.2.2.2.2.2))
          subst e
          simp [routed,route,Ne.symm cut.1] at transport
        · by_cases app : i = n
          · subst i
            obtain rfl := reg.tag_eq node cut.2.2.1
            have two : slot = 2 := by
              cases slot with
              | zero => contradiction
              | succ slot => cases slot with
                | zero => contradiction
                | succ slot => cases slot <;> first | rfl | simp [nativeSignature,Tag.aux,Polarity.flip] at decl
            subst slot
            have oldApp : rawMove g oldKey e ctx = (.application (.port n 0) (.port n 1),ctx) := layer oldKey reg w node
            simp only [rawRead,NativeBalancedFanRead.decode.eq_2,oldApp] at hit
            obtain ⟨u,hu,rest⟩ := Option.bind_eq_some_iff.mp hit
            obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp rest
            cases k with
            | zero => contradiction
            | succ k =>
              have fnLayer := layer oldKey reg cut.2.2.2.2.2.symm cut.2.1 (ctx := ctx)
              cases top : ctx (oldKey p .dupPos) with
              | nil =>
                simp only [NativeBalancedFanRead.decode.eq_2,fnLayer,action,top] at hu
                contradiction
              | cons b tail =>
                let next := setStack ctx (oldKey p .dupPos) tail
                have restore_ : push (oldKey p .dupPos) b next = ctx := restore top
                obtain ⟨_,fnOld,popNew,appNew,argNew⟩ := app_layers wf cut negKey posKey w transport b next
                rw [restore_] at fnOld popNew argNew
                simp only [NativeBalancedFanRead.decode.eq_2,fnOld] at hu
                have sign : AtSign nativeSignature bd g (.port p (b.toNat+1)) .neg := by
                  cases b <;> exact ⟨_,cut.2.1,rfl⟩
                have hfn : Reads (rawMove (output g p n) key) env next (.port (g.nextId+b.toNat) 0) u :=
                  ih k (by omega) sign (arm_route b) (by cases b <;> exact hu)
                have harg := ih (k+1) (by omega)
                  (show AtSign nativeSignature bd g (.port n 1) .neg from ⟨_,cut.2.2.1,rfl⟩)
                  (arg_route cut.1) hv
                exact follow_read popNew (app_read appNew hfn (follow_read argNew harg))
          · have old := layer oldKey reg w node (ctx := ctx)
            have newPort := move reg cut w transport (unchanged ⟨obj,app⟩)
            have newView := layer key after newPort (contract_retains_node node obj app) (ctx := ctx)
            rw [← keys i tag node obj app] at newView
            have sub := action_children (bd := bd) node ⟨obj,app⟩ decl (oldKey i tag) ctx
            rcases v : action (some (tag,oldKey i tag)) i slot ctx with ⟨view,next⟩
            rw [v] at old newView sub
            exact layer_transfer old newView sub
              (fun h read => ih k (by omega) h.2 (unchanged h.1) read) hit

/-- Reverse finite-read transport: the result front determines the same
branch that the old function would pop; the argument restores its stack. -/
theorem backward [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (cut : ActiveAt nativeSignature g p n .dupPos .app)
    (keys : RetainedKeys g p n oldKey key)
    (negKey : key (g.nextId+2) .dupNeg = oldKey p .dupPos)
    (posKey : key (g.nextId+3) .dupPos = oldKey p .dupPos)
    (valid : AtSign nativeSignature bd g e .neg) (transport : routed g p n e = some z)
    (hit : rawRead (output g p n) key fuel env ctx z = some t) :
    ∃ k, rawRead g oldKey k env ctx e = some t := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (native_patch false)))
  induction fuel using Nat.strongRecOn generalizing env ctx e z t with
  | ind fuel ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      obtain ⟨target,w⟩ := wire_exists wf valid
      have positive := wire_flip wf valid w
      cases target with
      | pin i =>
        have newMate := ReadbackSockets.mate_of_wire after (move reg cut w transport rfl)
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,newMate] at hit
        contradiction
      | port i slot =>
        obtain ⟨tag,node,decl⟩ := positive
        by_cases obj : i = p
        · subst i
          obtain rfl := reg.tag_eq node cut.2.1
          have zero : slot = 0 := by
            cases slot with
            | zero => rfl
            | succ slot => cases slot with
              | zero => contradiction
              | succ slot => cases slot <;> simp [nativeSignature,Tag.aux,Polarity.flip] at decl
          subst slot
          have eq := Option.some.inj ((ReadbackSockets.mate_of_wire reg w.symm).symm.trans
            (ReadbackSockets.mate_of_wire reg cut.2.2.2.2.2))
          subst e
          simp [routed,route,Ne.symm cut.1] at transport
        · by_cases app : i = n
          · subst i
            obtain rfl := reg.tag_eq node cut.2.2.1
            have two : slot = 2 := by
              cases slot with
              | zero => contradiction
              | succ slot => cases slot with
                | zero => contradiction
                | succ slot => cases slot <;> first | rfl | simp [nativeSignature,Tag.aux,Polarity.flip] at decl
            subst slot
            have born : (g.nextId+3,Tag.dupPos) ∈ (output g p n).nodes := front_node g p n true
            have newLayer := layer key after (move reg cut w transport (result_route cut.1)) born (ctx := ctx)
            rw [posKey] at newLayer
            cases top : ctx (oldKey p .dupPos) with
            | nil =>
              simp only [rawRead,NativeBalancedFanRead.decode.eq_2,newLayer,action,top] at hit
              contradiction
            | cons b tail =>
              let next := setStack ctx (oldKey p .dupPos) tail
              have restore_ : push (oldKey p .dupPos) b next = ctx := restore top
              obtain ⟨oldApp,fnOld,popNew,appNew,argNew⟩ := app_layers wf cut negKey posKey w transport b next
              rw [restore_] at oldApp fnOld popNew argNew
              simp only [rawRead,NativeBalancedFanRead.decode.eq_2,popNew] at hit
              cases k with
              | zero => contradiction
              | succ k =>
                simp only [NativeBalancedFanRead.decode.eq_2,appNew] at hit
                obtain ⟨u,hu,rest⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp rest
                cases k with
                | zero => contradiction
                | succ k =>
                  simp only [NativeBalancedFanRead.decode.eq_2,argNew] at hv
                  have sign : AtSign nativeSignature bd g (.port p (b.toNat+1)) .neg := by
                    cases b <;> exact ⟨_,cut.2.1,rfl⟩
                  have hfn := ih (k+1) (by omega) sign (arm_route b) hu
                  have harg := ih k (by omega)
                    (show AtSign nativeSignature bd g (.port n 1) .neg from ⟨_,cut.2.2.1,rfl⟩)
                    (arg_route cut.1) hv
                  have hf : Reads (rawMove g oldKey) env next (.port p (if b then 2 else 1)) u := by
                    cases b <;> exact hfn
                  exact app_read oldApp (follow_read fnOld hf) harg
          · have old := layer oldKey reg w node (ctx := ctx)
            have newPort := move reg cut w transport (unchanged ⟨obj,app⟩)
            have newView := layer key after newPort (contract_retains_node node obj app) (ctx := ctx)
            rw [← keys i tag node obj app] at newView
            have sub := action_children (bd := bd) node ⟨obj,app⟩ decl (oldKey i tag) ctx
            rcases v : action (some (tag,oldKey i tag)) i slot ctx with ⟨view,next⟩
            rw [v] at old newView sub
            exact layer_transfer newView old sub
              (fun h read => ih k (by omega) h.2 (unchanged h.1) read) hit

/-- Four actual production records. The APP copies and the two differently
polarized fronts use the same consumed producers and distinct output slots. -/
theorem birth_records (step : RefFire o r f s)
    (rule : f.action.positive = .dupPos ∧ f.action.negative = .app)
    (records : NativeKeyedFanControl.Recorded r) :
    ∃ left right,
      NativeRetainedFanNames.record r f.positiveId .dupPos = some left ∧
      NativeRetainedFanNames.record r f.negativeId .app = some right ∧
      (∀ b : Bool, NativeRetainedFanNames.record s (f.before.nextId+b.toNat) .app =
        some (.output f.action b.toNat left right)) ∧
      (∀ j : Bool, NativeRetainedFanNames.record s (f.before.nextId+(2+j.toNat))
        (if j then .dupPos else .dupNeg) = some (.output f.action (2+j.toNat) left right)) := by
  cases step with
  | @fire p n a b rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    rw [native_patch] at selected
    cases selected
    obtain ⟨left,hl⟩ := records live.2.1
    obtain ⟨right,hr⟩ := records live.2.2.1
    refine ⟨left,right,hl,hr,?_,?_⟩
    · intro b
      exact NativeKeyedFanControl.record_output (o := o) (RefFire.fire live (native_patch _)) hl hr
        (net := patch) rfl (by cases b <;> rfl)
    · intro j
      exact NativeKeyedFanControl.record_output (o := o) (RefFire.fire live (native_patch _)) hl hr
        (net := patch) rfl (by cases j <;> rfl)

/-- The argument negative fan and result positive fan carry exactly the
old positive-fan request key under the genuine producer interpretation. -/
theorem front_keys (step : RefFire o r f s)
    (rule : f.action.positive = .dupPos ∧ f.action.negative = .app)
    (records : NativeKeyedFanControl.Recorded r) (j : Bool) :
    NativeRetainedFanNames.labelKey s (f.before.nextId+(2+j.toNat)) (if j then .dupPos else .dupNeg) =
      NativeRetainedFanNames.labelKey r f.positiveId .dupPos := by
  obtain ⟨left,right,hl,_,_,born⟩ := birth_records step rule records
  have out := born j
  cases j <;>
    change ((NativeRetainedFanNames.record _ _ _).bind LampingReadbackConstruction.fork).map Prod.fst =
      ((NativeRetainedFanNames.record _ _ _).bind LampingReadbackConstruction.fork).map Prod.fst
  all_goals
    rw [out,hl]
    have pairing : f.action.pairing = none := by
      cases step with
      | fire active selected => obtain ⟨rfl,rfl⟩ := rule; rfl
    simp only [Option.bind_some,LampingReadbackConstruction.fork,pairing,rule.1,ite_true]
    cases LampingReadbackConstruction.fork left <;> rfl

/-- Full finite keyed root equivalence for the actual physical rule.
Fuel may change; neither whole target reading nor branch stability is assumed. -/
theorem fire_root_equiv (wf : r.net.WellFormed nativeSignature [.neg])
    (step : RefFire o r f s)
    (rule : f.action.positive = .dupPos ∧ f.action.negative = .app)
    (records : NativeKeyedFanControl.Recorded r) :
    (∃ fuel, rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead s.net (NativeRetainedFanNames.labelKey s) fuel env ctx (.pin 0) = some t) := by
  have fronts := front_keys step rule records
  have keys := NativeRetainedFanNames.retained_labelKeys step
  cases step with
  | @fire p n a b rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    rw [native_patch] at selected
    cases selected
    exact ⟨fun ⟨_,hit⟩ => forward (e := .pin 0) (z := .pin 0) wf live keys (fronts false) (fronts true) rfl rfl hit,
      fun ⟨_,hit⟩ => backward (e := .pin 0) (z := .pin 0) wf live keys (fronts false) (fronts true) rfl rfl hit⟩

/-- Arbitrary compiled history supplies every physical and producer premise. -/
theorem compiled_root_equiv (closed : source.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A source) r)
    (step : RefFire o r f s)
    (rule : f.action.positive = .dupPos ∧ f.action.negative = .app) :
    (∃ fuel, rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead s.net (NativeRetainedFanNames.labelKey s) fuel env ctx (.pin 0) = some t) :=
  fire_root_equiv (reference_compiled_wellFormed closed pre) step rule
    (NativeKeyedFanControl.compiled_recorded closed pre)

end S8S10.PortOrigin.NativeKeyedAppCopy
