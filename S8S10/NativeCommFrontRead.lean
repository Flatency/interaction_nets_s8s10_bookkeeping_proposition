import S8S10.NativeAnnCorridor
import S8S10.NativeReadCorridorTransfer
import S8S10.NativeRetainedFanNamesCore
import S8S10.CommInstalledPorts
import S8S10.PortOriginPatch
import S8S10.ContractWellFormed

/-! Local keyed-reader semantics of an actual COMM with distinct old keys
and a negative request whose recovered front bit is true. No claim is made
for a copied (front=false) request, equal keys, or whole-root transfer. -/
namespace S8S10.PortOrigin.NativeCommFrontRead

open NativeBalancedFanRead (action rawMove rawRead setStack)
open NativeAnnCorridor (slot)
open FanContext (Context push)
open LampingReadbackConstruction (ForkKey fork)
open NativeRetainedFanNames (record labelKey)
open NativeReadCorridorTransfer (Skip)
open CommInstalledPorts (comm patch)

/-- Updating one request stack commutes with pushing a different request. -/
theorem set_push [DecidableEq K] {p q : K} (ne : p ≠ q)
    (ctx : Context K) (tail : List Bool) (j : Bool) :
    setStack (push q j ctx) p tail = push q j (setStack ctx p tail) := by
  funext k
  by_cases hp : k = p <;> by_cases hq : k = q <;>
    simp_all [setStack,push]

theorem pop [DecidableEq K] {p : K} (top : ctx p = i :: tail) (n : Nat) :
    action (some (.dupPos,p)) n 0 ctx =
      (.follow (.port n (slot i)),setStack ctx p tail) := by
  simp only [action,top,slot]

/-- The old push-q/pop-p crossing and the new pop-p/push-q crossing
leave exactly the same complete context. The positive stack chooses i. -/
theorem exchange [DecidableEq K] {p q : K} (ne : p ≠ q)
    (top : ctx p = i :: tail) (j : Bool) (oldPos oldNeg column row : Nat) :
    action (some (.dupNeg,q)) oldNeg (slot j) ctx =
      (.follow (.port oldNeg 0),push q j ctx) ∧
    action (some (.dupPos,p)) oldPos 0 (push q j ctx) =
      (.follow (.port oldPos (slot i)),push q j (setStack ctx p tail)) ∧
    action (some (.dupPos,p)) column 0 ctx =
      (.follow (.port column (slot i)),setStack ctx p tail) ∧
    action (some (.dupNeg,q)) row (slot j) (setStack ctx p tail) =
      (.follow (.port row 0),push q j (setStack ctx p tail)) := by
  refine ⟨NativeAnnCorridor.enter q j oldNeg ctx,?_,pop top column,
    NativeAnnCorridor.enter q j row _⟩
  rw [pop (by simpa [push,ne] using top),set_push ne]

/-- The old negative hop cannot supply the missing *different* positive
key. Both orders block; their contexts at failure need not coincide. -/
theorem empty [DecidableEq K] {p q : K} (ne : p ≠ q)
    (nil : ctx p = []) (j : Bool) (oldPos column : Nat) :
    action (some (.dupPos,p)) oldPos 0 (push q j ctx) = (.stuck,push q j ctx) ∧
    action (some (.dupPos,p)) column 0 ctx = (.stuck,ctx) := by
  simp [action,push,ne,nil]

/-- These are the actual RHS slots, not assigned names for a model grid. -/
theorem fork_slots (left : fork x = some (p,front))
    (right : fork y = some (q,true)) (i j : Bool) :
    fork (.output comm i.toNat x y) = some (q,true) ∧
    fork (.output comm (2+j.toNat) x y) = some (p,true) := by
  cases i <;> cases j <;> simp [fork,comm,actionOf,left,right]

private theorem record_born (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (declared : patch.nodes.lookup k = some tag) :
    record u (f.before.nextId+k) tag = some (.output comm k x y) := by
  obtain ⟨_,_,past⟩ := CommInstalledPorts.after_fire fire act
  have initial := fire.initialNet_eq
  unfold record at left right ⊢
  have source : u.source? = r.source? := congrArg (fun g => Readback.graphInput? (graphOf g)) initial
  rw [source]
  cases src : r.source? with
  | none => simp [src] at left
  | some t =>
    simp only [src,Option.bind_some] at left right ⊢
    unfold CompleteMeetingKeys.vertex at left right ⊢
    simp only [SourcePlacementRecovery.placement,initial,past]
    have fresh : ¬ f.before.nextId+k < f.before.nextId := by omega
    simp only [TotalProducerHistory.extract,if_neg fresh,Nat.add_sub_cancel_left,
      act,TotalProducerHistory.rhs]
    change (do
      guard (patch.nodes.lookup k == some tag)
      return TotalProducerHistory.Tree.output comm k
        (← TotalProducerHistory.extract (CompiledSiteNames.seed (SourcePlacementRecovery.placement r) t)
          r.initialNet r.past f.positiveId .dupPos)
        (← TotalProducerHistory.extract (CompiledSiteNames.seed (SourcePlacementRecovery.placement r) t)
          r.initialNet r.past f.negativeId .dupNeg)) = _
    simp [declared,guard,left,right]

/-- Recover the public label keys on installed rows and columns directly
from the old recorded trees. Only the negative decoded front is restricted. -/
theorem installed_keys (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,true)) (i j : Bool) :
    labelKey r f.positiveId .dupPos = some p ∧
    labelKey r f.negativeId .dupNeg = some q ∧
    labelKey u (f.before.nextId+i.toNat) .dupNeg = some q ∧
    labelKey u (f.before.nextId+(2+j.toNat)) .dupPos = some p := by
  have row := record_born fire act left right (CommInstalledPorts.slots i j).1
  have col := record_born fire act left right (CommInstalledPorts.slots i j).2
  obtain ⟨rowKey,colKey⟩ := fork_slots px qy i j
  simp only [labelKey,LampingReadbackConstruction.nativeFan,beq_self_eq_true,
    Bool.or_true,Bool.true_or,ite_true,NativeRetainedFanNames.key,left,right,row,col,
    Option.bind_some,px,qy,rowKey,colKey,Option.map_some]
  trivial


private theorem active (fire : RefFire o r f u) (act : f.action = comm) :
    ActiveAt nativeSignature r.net f.positiveId f.negativeId .dupPos .dupNeg := by
  have prior : ActiveAt nativeSignature r.net f.positiveId f.negativeId
      f.action.positive f.action.negative := by cases fire; assumption
  simpa only [act,comm,actionOf] using prior

/-- Every old physical edge is routed by the real COMM installer. This
also covers auxiliary feedback edges; it does not bound their traversal. -/
theorem installed_route (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (wire : r.net.HasWire e d)
    (left : FanNativeWires.route .dupPos f.positiveId f.negativeId f.before.nextId e = some e')
    (right : FanNativeWires.route .dupPos f.positiveId f.negativeId f.before.nextId d = some d') :
    u.net.HasWire e' d' := by
  obtain ⟨base,net,_⟩ := CommInstalledPorts.after_fire fire act
  rw [base] at left right
  rw [net]
  exact (FanNativeWires.wire_iff (.of_wellFormed wf) (active fire act) (.inl rfl)
    (show nativeRhs false .dupPos .dupNeg = some patch from rfl) e' d').mpr
      (.inl ⟨e,d,wire,left,right⟩)

private theorem route_away (away : e.away a b) :
    FanNativeWires.route .dupPos a b base e = some e := by
  cases e with
  | pin => rfl
  | port n k => simp [FanNativeWires.route,away.1,away.2]

private theorem route_neg (ne : a ≠ b) (j : Bool) :
    FanNativeWires.route .dupPos a b base (.port b (slot j)) =
      some (.port (base+(2+j.toNat)) 0) := by
  cases j <;> simp [FanNativeWires.route,slot,Ne.symm ne]

/-- The positive auxiliary interface is represented by the new row's
principal, in the installer's actual endpoint map. -/
theorem route_pos (i : Bool) :
    FanNativeWires.route .dupPos a b base (.port a (slot i)) =
      some (.port (base+i.toNat) 0) := by
  cases i <;> simp [FanNativeWires.route,slot]

private theorem lookup_mem {xs : List (Nat × Tag)} (hit : xs.lookup n = some tag) :
    (n,tag) ∈ xs := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
  simp

/-- Actual entry and grid wires, interpreted by the executable mate/label
readers. No post-installation reader result is a hypothesis. -/
theorem geometry (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (entry : r.net.HasWire e (.port f.negativeId (slot j)))
    (away : e.away f.positiveId f.negativeId) (i : Bool) :
    Readback.mate r.net e = some (.port f.negativeId (slot j)) ∧
    Readback.mate r.net (.port f.negativeId 0) = some (.port f.positiveId 0) ∧
    Readback.label r.net f.positiveId = some .dupPos ∧
    Readback.label r.net f.negativeId = some .dupNeg ∧
    Readback.mate u.net e = some (.port (f.before.nextId+(2+j.toNat)) 0) ∧
    Readback.mate u.net (.port (f.before.nextId+(2+j.toNat)) (slot i)) =
      some (.port (f.before.nextId+i.toNat) (slot j)) ∧
    Readback.label u.net (f.before.nextId+i.toNat) = some .dupNeg ∧
    Readback.label u.net (f.before.nextId+(2+j.toNat)) = some .dupPos := by
  have live := active fire act
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have rh := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  have enterWire := installed_route wf fire act entry (route_away away) (route_neg live.1 j)
  have grid := (CommInstalledPorts.installed_wire fire act i j).symm
  have slots := CommInstalledPorts.installed_slots fire act i j
  have width (b : Bool) : 1+b.toNat = slot b := by cases b <;> rfl
  rw [width,width] at grid
  exact ⟨ReadbackSockets.mate_of_wire rg entry,
    ReadbackSockets.mate_of_wire rg live.2.2.2.2.2.symm,
    ReadbackSockets.label_of_mem rg live.2.1,
    ReadbackSockets.label_of_mem rg live.2.2.1,
    ReadbackSockets.mate_of_wire rh enterWire,ReadbackSockets.mate_of_wire rh grid,
    ReadbackSockets.label_of_mem rh (lookup_mem slots.1),
    ReadbackSockets.label_of_mem rh (lookup_mem slots.2)⟩

/-- From the same surviving negative entrance, the two actual readers
perform push-q/pop-p and pop-p/push-q respectively. They reach the same
positive interface under the actual routing map, with equal complete
contexts. This is one crossing, not a bound on a feedback corridor. -/
theorem crossing (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,true)) (ne : p ≠ q)
    (entry : r.net.HasWire e (.port f.negativeId (slot j)))
    (away : e.away f.positiveId f.negativeId)
    (top : ctx (some p) = i :: tail) :
    Patch.routes false i j = [.grid j i] ∧
    Skip (rawMove r.net (labelKey r)) 2 (e,ctx)
      (.port f.positiveId (slot i),push (some q) j (setStack ctx (some p) tail)) ∧
    Skip (rawMove u.net (labelKey u)) 2 (e,ctx)
      (.port (f.before.nextId+i.toNat) 0,push (some q) j (setStack ctx (some p) tail)) ∧
    FanNativeWires.route .dupPos f.positiveId f.negativeId f.before.nextId
      (.port f.positiveId (slot i)) = some (.port (f.before.nextId+i.toNat) 0) := by
  obtain ⟨oldEntry,principal,pos,neg,newEntry,grid,row,col⟩ := geometry wf fire act entry away i
  obtain ⟨kp,kq,kr,kc⟩ := installed_keys fire act left right px qy i j
  obtain ⟨one,two,three,four⟩ := exchange (K := Option ForkKey)
    (fun eq => ne (Option.some.inj eq)) top j f.positiveId f.negativeId
      (f.before.nextId+(2+j.toNat)) (f.before.nextId+i.toNat)
  have old1 : rawMove r.net (labelKey r) e ctx =
      (.follow (.port f.negativeId 0),push (some q) j ctx) := by
    simpa only [rawMove,oldEntry,neg,Option.map_some,kq] using one
  have old2 : rawMove r.net (labelKey r) (.port f.negativeId 0) (push (some q) j ctx) =
      (.follow (.port f.positiveId (slot i)),push (some q) j (setStack ctx (some p) tail)) := by
    simpa only [rawMove,principal,pos,Option.map_some,kp] using two
  have new1 : rawMove u.net (labelKey u) e ctx =
      (.follow (.port (f.before.nextId+(2+j.toNat)) (slot i)),setStack ctx (some p) tail) := by
    simpa only [rawMove,newEntry,col,Option.map_some,kc] using three
  have new2 : rawMove u.net (labelKey u)
      (.port (f.before.nextId+(2+j.toNat)) (slot i)) (setStack ctx (some p) tail) =
      (.follow (.port (f.before.nextId+i.toNat) 0),push (some q) j (setStack ctx (some p) tail)) := by
    simpa only [rawMove,grid,row,Option.map_some,kr] using four
  exact ⟨Patch.routes_comm i j,
    .next (q := (.port f.negativeId 0,push (some q) j ctx)) old1 (.next old2 .nil),
    .next (q := (.port (f.before.nextId+(2+j.toNat)) (slot i),setStack ctx (some p) tail))
      new1 (.next new2 .nil),route_pos i⟩

/-- On an empty positive-key stack, neither real reader can pass this
entrance at any fuel. The old reader pushes q before blocking on p. -/
theorem crossing_empty (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,true)) (ne : p ≠ q)
    (entry : r.net.HasWire e (.port f.negativeId (slot j)))
    (away : e.away f.positiveId f.negativeId)
    (nil : ctx (some p) = []) (fuel : Nat) (env : List Nat) :
    rawRead r.net (labelKey r) fuel env ctx e = none ∧
    rawRead u.net (labelKey u) fuel env ctx e = none := by
  obtain ⟨oldEntry,principal,pos,neg,newEntry,_,_,col⟩ := geometry wf fire act entry away false
  obtain ⟨kp,kq,_,kc⟩ := installed_keys fire act left right px qy false j
  have neq : (some p : Option ForkKey) ≠ some q := fun eq => ne (Option.some.inj eq)
  have one : rawMove r.net (labelKey r) e ctx =
      (.follow (.port f.negativeId 0),push (some q) j ctx) := by
    simpa only [rawMove,oldEntry,neg,Option.map_some,kq] using NativeAnnCorridor.enter (some q) j f.negativeId ctx
  obtain ⟨old,new⟩ := empty neq nil j f.positiveId (f.before.nextId+(2+j.toNat))
  have two : rawMove r.net (labelKey r) (.port f.negativeId 0) (push (some q) j ctx) =
      (.stuck,push (some q) j ctx) := by
    simpa only [rawMove,principal,pos,Option.map_some,kp] using old
  have zero : rawMove u.net (labelKey u) e ctx = (.stuck,ctx) := by
    simpa only [rawMove,newEntry,col,Option.map_some,kc] using new
  cases fuel with
  | zero => exact ⟨rfl,rfl⟩
  | succ k =>
    constructor
    · cases k <;> simp only [rawRead,NativeBalancedFanRead.decode,one,two]
    · simp only [rawRead,NativeBalancedFanRead.decode,zero]

end S8S10.PortOrigin.NativeCommFrontRead
