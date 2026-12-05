import S8S10.NativeCommFrontRead
import S8S10.NativeAnnEntryGeometry
import S8S10.NativeAnnRetainedLayer
import S8S10.NativeRetainedFanKeyStability
import S8S10.NativeRelationalRead

/-! General front=true, distinct-key COMM readback. Actual endpoint routing
relates old negative entrances to new negative entrances. Internal feedback
is traversed by induction on the remaining positive-key stack. -/
namespace S8S10.PortOrigin.NativeCommFrontAlignment

open FanContext (Context push)
open NativeBalancedFanRead (rawMove rawRead setStack)
open NativeAnnCorridor (slot)
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey fork)
open NativeReadCorridorTransfer (Skip Children)
open NativeRelationalRead (Point Layer Alignment)
open NativeAnnEntryGeometry
open NativeAnnRetainedLayer (Survivor)
open ContractPolarity (AtSign)
open CommInstalledPorts (comm)

abbrev Key := Option ForkKey
abbrev move (r : RefState) := rawMove r.net (labelKey r)
abbrev route (f : Frame) := FanNativeWires.route .dupPos f.positiveId f.negativeId f.before.nextId

/-- Principal N is internal to a crossing. All other negative old ports
are allowed, including the positive fan's two auxiliary endpoints. -/
def Valid (g : Net Tag) (bd : List Polarity) (f : Frame) (e : Endpoint) : Prop :=
  AtSign nativeSignature bd g e .neg ∧ e ≠ .port f.negativeId 0

def Related (g : Net Tag) (bd : List Polarity) (f : Frame) (a b : Point Key) : Prop :=
  a.env = b.env ∧ a.cursor.2 = b.cursor.2 ∧ Valid g bd f a.cursor.1 ∧
    route f a.cursor.1 = some b.cursor.1

private theorem active (fire : RefFire o r f u) (act : f.action = comm) :
    ActiveAt nativeSignature r.net f.positiveId f.negativeId .dupPos .dupNeg := by
  have h : ActiveAt nativeSignature r.net f.positiveId f.negativeId
      f.action.positive f.action.negative := by cases fire; assumption
  simpa only [act,comm,actionOf] using h

private theorem route_away (away : e.away f.positiveId f.negativeId) : route f e = some e := by
  cases e with
  | pin => rfl
  | port n k => simp [route,FanNativeWires.route,away.1,away.2]

private theorem route_neg (ne : f.positiveId ≠ f.negativeId) (j : Bool) :
    route f (.port f.negativeId (slot j)) = some (.port (f.before.nextId+(2+j.toNat)) 0) := by
  cases j <;> simp [route,FanNativeWires.route,slot,Ne.symm ne]

private theorem lookup_mem {xs : List (Nat × Tag)} (hit : xs.lookup n = some tag) : (n,tag) ∈ xs := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
  simp

private theorem survivor_related (valid : Survivor g bd f.positiveId f.negativeId e)
    (env : List Nat) (ctx : Context Key) : Related g bd f ⟨env,e,ctx⟩ ⟨env,e,ctx⟩ := by
  refine ⟨rfl,rfl,⟨valid.2,?_⟩,route_away valid.1⟩
  intro eq
  change e = .port f.negativeId 0 at eq
  subst e
  exact valid.1.2 rfl

private theorem match_layer
    (same : move r e ctx = move u e' ctx)
    (children : Children (Survivor r.net bd f.positiveId f.negativeId) (move r e ctx).1)
    (env : List Nat) :
    Layer (move r) (move u) (Related r.net bd f) ⟨env,e,ctx⟩ ⟨env,e',ctx⟩ := by
  rcases step : move r e ctx with ⟨v,c⟩
  have other := same.symm.trans step
  rw [step] at children
  cases v with
  | stuck => exact .stuck step other
  | binder => exact .binder step other rfl
  | abstraction => exact .lam step other (survivor_related children _ c)
  | application => exact .app step other (survivor_related children.1 _ c) (survivor_related children.2 _ c)
  | follow => exact .follow step other (survivor_related children _ c)

/-- A retained mate gives the same executable layer and related recursive
children. The public annotation is preserved by the actual fire. -/
theorem retained_layer (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (valid : Valid r.net bd f e) (routed : route f e = some e')
    (wire : r.net.HasWire e d) (outside : d.away f.positiveId f.negativeId)
    (env : List Nat) (ctx : Context Key) :
    Layer (move r) (move u) (Related r.net bd f) ⟨env,e,ctx⟩ ⟨env,e',ctx⟩ := by
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have rh := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  have oldMate := ReadbackSockets.mate_of_wire rg wire
  have newMate := ReadbackSockets.mate_of_wire rh
    (NativeCommFrontRead.installed_route wf fire act wire routed (route_away outside))
  have positive := wire_flip wf valid.1 wire
  have children := NativeAnnRetainedLayer.retained_children (key := labelKey r) wf oldMate outside positive ctx
  apply match_layer (f := f) (bd := bd) _ children env
  cases d with
  | pin => simp [move,rawMove,oldMate,newMate]
  | port n k =>
    obtain ⟨tag,node,_⟩ := positive
    have oldTag := ReadbackSockets.label_of_mem rg node
    have newNode : (n,tag) ∈ u.net.nodes := by
      rw [(CommInstalledPorts.after_fire fire act).2.1]
      exact contract_retains_node node outside.1 outside.2
    have newTag := ReadbackSockets.label_of_mem rh newNode
    simp only [move,rawMove,oldMate,newMate,oldTag,newTag,Option.map_some,
      NativeRetainedFanNames.labelKey_survives fire node outside.1 outside.2]

/-- Entrance and grid mates are read from actual installed wires, including
when e is an old positive auxiliary in feedback. -/
theorem crossing_geometry (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (wire : r.net.HasWire e (.port f.negativeId (slot j)))
    (routed : route f e = some e') (i : Bool) :
    Readback.mate r.net e = some (.port f.negativeId (slot j)) ∧
    Readback.mate r.net (.port f.negativeId 0) = some (.port f.positiveId 0) ∧
    Readback.label r.net f.positiveId = some .dupPos ∧
    Readback.label r.net f.negativeId = some .dupNeg ∧
    Readback.mate u.net e' = some (.port (f.before.nextId+(2+j.toNat)) 0) ∧
    Readback.mate u.net (.port (f.before.nextId+(2+j.toNat)) (slot i)) =
      some (.port (f.before.nextId+i.toNat) (slot j)) ∧
    Readback.label u.net (f.before.nextId+i.toNat) = some .dupNeg ∧
    Readback.label u.net (f.before.nextId+(2+j.toNat)) = some .dupPos := by
  have live := active fire act
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have rh := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  have enterWire := NativeCommFrontRead.installed_route wf fire act wire routed (route_neg live.1 j)
  have grid := (CommInstalledPorts.installed_wire fire act i j).symm
  have slots := CommInstalledPorts.installed_slots fire act i j
  have width (b : Bool) : 1+b.toNat = slot b := by cases b <;> rfl
  rw [width,width] at grid
  exact ⟨ReadbackSockets.mate_of_wire rg wire,
    ReadbackSockets.mate_of_wire rg live.2.2.2.2.2.symm,
    ReadbackSockets.label_of_mem rg live.2.1,ReadbackSockets.label_of_mem rg live.2.2.1,
    ReadbackSockets.mate_of_wire rh enterWire,ReadbackSockets.mate_of_wire rh grid,
    ReadbackSockets.label_of_mem rh (lookup_mem slots.1),ReadbackSockets.label_of_mem rh (lookup_mem slots.2)⟩

private theorem append (a : Skip m n s t) (b : Skip m k t u) : Skip m (n+k) s u := by
  induction a with
  | nil => simpa using b
  | next h _ ih => simpa only [Nat.add_right_comm] using Skip.next h (ih b)

/-- Every actual auxiliary matching normalizes to matching reader layers.
Positive-stack length decreases through all feedback; there is no constant
bound on the transparent paths. -/
theorem normalize (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,true)) (ne : p ≠ q)
    (valid : Valid r.net bd f e) (routed : route f e = some e')
    (env : List Nat) (ctx : Context Key) :
    ∃ n m pc qc, Skip (move r) n (e,ctx) pc ∧ Skip (move u) m (e',ctx) qc ∧
      Layer (move r) (move u) (Related r.net bd f) ⟨env,pc⟩ ⟨env,qc⟩ := by
  have live := active fire act
  have neq : (some p : Key) ≠ some q := fun eq => ne (Option.some.inj eq)
  generalize size : (ctx (some p)).length = k
  induction k using Nat.strongRecOn generalizing ctx e e' with
  | ind k ih =>
    obtain ⟨d,wire⟩ := wire_exists wf valid.1
    rcases entry_classification wf live valid.1 valid.2 wire with outside | ⟨j,rfl⟩
    · exact ⟨0,0,(e,ctx),(e',ctx),.nil,.nil,retained_layer wf fire act valid routed wire outside env ctx⟩
    · cases top : ctx (some p) with
      | nil =>
        obtain ⟨oldIn,principal,pos,neg,newIn,_,_,col⟩ := crossing_geometry wf fire act wire routed false
        obtain ⟨kp,kq,_,kc⟩ := NativeCommFrontRead.installed_keys fire act left right px qy false j
        obtain ⟨old,new⟩ := NativeCommFrontRead.empty neq top j f.positiveId (f.before.nextId+(2+j.toNat))
        have one : move r e ctx = (.follow (.port f.negativeId 0),push (some q) j ctx) := by
          simpa only [move,rawMove,oldIn,neg,Option.map_some,kq] using NativeAnnCorridor.enter (some q) j f.negativeId ctx
        have two : move r (.port f.negativeId 0) (push (some q) j ctx) = (.stuck,push (some q) j ctx) := by
          simpa only [move,rawMove,principal,pos,Option.map_some,kp] using old
        have zero : move u e' ctx = (.stuck,ctx) := by
          simpa only [move,rawMove,newIn,col,Option.map_some,kc] using new
        exact ⟨1,0,(.port f.negativeId 0,push (some q) j ctx),(e',ctx),
          .next one .nil,.nil,.stuck two zero⟩
      | cons i tail =>
        obtain ⟨oldIn,principal,pos,neg,newIn,grid,row,col⟩ := crossing_geometry wf fire act wire routed i
        obtain ⟨kp,kq,kr,kc⟩ := NativeCommFrontRead.installed_keys fire act left right px qy i j
        obtain ⟨one,two,three,four⟩ := NativeCommFrontRead.exchange neq top j f.positiveId f.negativeId
          (f.before.nextId+(2+j.toNat)) (f.before.nextId+i.toNat)
        let next := push (some q) j (setStack ctx (some p) tail)
        have old1 : move r e ctx = (.follow (.port f.negativeId 0),push (some q) j ctx) := by
          simpa only [move,rawMove,oldIn,neg,Option.map_some,kq] using one
        have old2 : move r (.port f.negativeId 0) (push (some q) j ctx) =
            (.follow (.port f.positiveId (slot i)),next) := by
          simpa only [move,rawMove,principal,pos,Option.map_some,kp] using two
        have new1 : move u e' ctx =
            (.follow (.port (f.before.nextId+(2+j.toNat)) (slot i)),setStack ctx (some p) tail) := by
          simpa only [move,rawMove,newIn,col,Option.map_some,kc] using three
        have new2 : move u (.port (f.before.nextId+(2+j.toNat)) (slot i)) (setStack ctx (some p) tail) =
            (.follow (.port (f.before.nextId+i.toNat) 0),next) := by
          simpa only [move,rawMove,grid,row,Option.map_some,kr] using four
        have nextValid : Valid r.net bd f (.port f.positiveId (slot i)) :=
          ⟨positive_aux_negative live i,fun eq => live.1 (Endpoint.port.inj eq).1⟩
        have nextSize : (next (some p)).length = tail.length := by simp [next,push,setStack,neq]
        have small : tail.length < k := by rw [top] at size; simp only [List.length_cons] at size; omega
        obtain ⟨n,m,pc,qc,walkL,walkR,layer⟩ := ih tail.length small nextValid
          (NativeCommFrontRead.route_pos i) next nextSize
        have first : Skip (move r) 2 (e,ctx) (.port f.positiveId (slot i),next) :=
          .next (q := (.port f.negativeId 0,push (some q) j ctx)) old1 (.next old2 .nil)
        have second : Skip (move u) 2 (e',ctx) (.port (f.before.nextId+i.toNat) 0,next) :=
          .next (q := (.port (f.before.nextId+(2+j.toNat)) (slot i),setStack ctx (some p) tail))
            new1 (.next new2 .nil)
        exact ⟨2+n,2+m,pc,qc,append first walkL,append second walkR,layer⟩

/-- Actual COMM supplies the checked relational reader interface for every
routed negative entrance and every incoming context and environment. -/
theorem alignment (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,true)) (ne : p ≠ q) :
    Alignment (move r) (move u) (Related r.net bd f) := by
  rintro ⟨env,e,ctx⟩ ⟨env',e',ctx'⟩ ⟨henv,hctx,valid,routed⟩
  cases henv
  cases hctx
  exact normalize wf fire act left right px qy ne valid routed env ctx

/-- Whole-root finite readback equivalence for every actual COMM in this
front=true, distinct recovered-key class. No eventual matching read result
is assumed. -/
theorem root_equiv (wf : r.net.WellFormed nativeSignature [.neg])
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,true)) (ne : p ≠ q)
    (ctx : Context Key) :
    (∃ fuel, rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead u.net (labelKey u) fuel [] ctx (.pin 0) = some t) := by
  exact NativeRelationalRead.iff_readable (alignment wf fire act left right px qy ne)
    (show Related r.net [.neg] f ⟨[],.pin 0,ctx⟩ ⟨[],.pin 0,ctx⟩ from
      ⟨rfl,rfl,⟨rfl,by intro h; cases h⟩,rfl⟩)

end S8S10.PortOrigin.NativeCommFrontAlignment
