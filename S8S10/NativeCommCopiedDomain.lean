import S8S10.NativeCommCopiedLocal
import S8S10.NativeCommFrontAlignment

/-! Conditional front=false readback on a physically closed entrance domain.
No claim that every compiled COMM admits the required support exclusion. -/
namespace S8S10.PortOrigin.NativeCommCopiedDomain

open FanContext (Context push)
open NativeBalancedFanRead (rawMove rawRead setStack)
open NativeAnnCorridor (slot)
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey fork)
open NativeReadCorridorTransfer (Skip Children)
open NativeRelationalRead (Point Layer Alignment)
open NativeAnnEntryGeometry
open NativeAnnRetainedLayer (Survivor)
open NativeCommCopiedLocal (Family AgreeOutside SafeNext)
open NativeCommFrontAlignment (Key move route Valid)
open CommInstalledPorts (comm)

/-- The closure assumptions inspect the old actual reader and wires only.
The internal N principal is deliberately outside the entrance domain: a COMM
crossing skips it and closes at P_i. No equality of read results is assumed. -/
structure ClosedDomain (r : RefState) (bd : List Polarity) (f : Frame)
    (p q : ForkKey) (D : Endpoint → Prop) : Prop where
  valid : ∀ e, D e → Valid r.net bd f e
  safe : ∀ e, D e → SafeNext r.net (labelKey r) (Family p q) e
  retained : ∀ e d, D e → r.net.HasWire e d → d.away f.positiveId f.negativeId →
    ∀ ctx, Children D (move r e ctx).1
  crossing : ∀ e j, D e → r.net.HasWire e (.port f.negativeId (slot j)) →
    ∀ i, D (.port f.positiveId (slot i))

def Related (f : Frame) (p q : ForkKey) (D : Endpoint → Prop)
    (a b : Point Key) : Prop :=
  a.env = b.env ∧ AgreeOutside (Family p q) a.cursor.2 b.cursor.2 ∧
    D a.cursor.1 ∧ route f a.cursor.1 = some b.cursor.1

/-- The selecting stack is not one of the ignored stacks. -/
theorem positive_outside (ne : p ≠ q) : ¬ Family p q (some p) := by
  obtain ⟨_,cp,_,_⟩ := NativeCommCopiedLocal.copy_apart ne
  rintro (h | h | h)
  · exact ne (Option.some.inj h)
  · exact cp false (Option.some.inj h).symm
  · exact cp true (Option.some.inj h).symm

private theorem option_apart {p q : ForkKey} (ne : p ≠ q) :
    NativeCommCopiedLocal.Apart (some p) (some q) (fun i => some (.copy p i q)) := by
  obtain ⟨pq,cp,cq,cc⟩ := NativeCommCopiedLocal.copy_apart ne
  exact ⟨fun h => pq (Option.some.inj h),fun i h => cp i (Option.some.inj h),
    fun i h => cq i (Option.some.inj h),fun h => cc (Option.some.inj h)⟩

/-- Crossings may write different ignored keys; only their p pop matters
outside the family. Retained negative fans are covered by action_outside. -/
theorem crossing_agrees (agree : AgreeOutside (Family p q) s t)
    (i j : Bool) (tail : List Bool) :
    AgreeOutside (Family p q)
      (push (some q) j (setStack s (some p) tail))
      (push (some (.copy p i q)) j (setStack t (some p) tail)) := by
  intro k outside
  have hq : k ≠ some q := fun h => outside (.inl h)
  have hc : k ≠ some (.copy p i q) := by
    cases i
    · exact fun h => outside (.inr (.inl h))
    · exact fun h => outside (.inr (.inr h))
  simp only [push,if_neg hq,if_neg hc]
  by_cases hp : k = some p
  · simp [setStack,hp]
  · simp [setStack,hp,agree k outside]

private theorem route_away (away : e.away f.positiveId f.negativeId) : route f e = some e := by
  cases e with
  | pin => rfl
  | port n k => simp [route,FanNativeWires.route,away.1,away.2]

private theorem active (fire : RefFire o r f u) (act : f.action = comm) :
    ActiveAt nativeSignature r.net f.positiveId f.negativeId .dupPos .dupNeg := by
  have h : ActiveAt nativeSignature r.net f.positiveId f.negativeId
      f.action.positive f.action.negative := by cases fire; assumption
  simpa only [act,comm,actionOf] using h

private theorem child_related (valid : Survivor g bd f.positiveId f.negativeId e)
    (inside : D e) (agree : AgreeOutside (Family p q) s t) (env : List Nat) :
    Related f p q D ⟨env,e,s⟩ ⟨env,e,t⟩ :=
  ⟨rfl,agree,inside,route_away valid.1⟩

private theorem match_layer
    (same : (move r e s).1 = (move u e' t).1)
    (agree : AgreeOutside (Family p q) (move r e s).2 (move u e' t).2)
    (children : Children (Survivor r.net bd f.positiveId f.negativeId) (move r e s).1)
    (closed : Children D (move r e s).1) (env : List Nat) :
    Layer (move r) (move u) (Related f p q D) ⟨env,e,s⟩ ⟨env,e',t⟩ := by
  rcases left : move r e s with ⟨v,c⟩
  rcases right : move u e' t with ⟨w,d⟩
  rw [left,right] at same agree
  cases same
  rw [left] at children closed
  cases v with
  | stuck => exact .stuck left right
  | binder => exact .binder left right rfl
  | abstraction => exact .lam left right (child_related children closed agree _)
  | application => exact .app left right (child_related children.1 closed.1 agree _) (child_related children.2 closed.2 agree _)
  | follow => exact .follow left right (child_related children closed agree _)

/-- A retained layer is observable-equivalent under support exclusion even
when a retained negative fan pushes an ignored key. -/
theorem retained_layer (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (domain : ClosedDomain r bd f p q D) (inside : D e)
    (routed : route f e = some e') (wire : r.net.HasWire e d)
    (outside : d.away f.positiveId f.negativeId)
    (agree : AgreeOutside (Family p q) s t) (env : List Nat) :
    Layer (move r) (move u) (Related f p q D) ⟨env,e,s⟩ ⟨env,e',t⟩ := by
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have rh := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  have oldMate := ReadbackSockets.mate_of_wire rg wire
  have newMate := ReadbackSockets.mate_of_wire rh
    (NativeCommFrontRead.installed_route wf fire act wire routed (route_away outside))
  have positive := wire_flip wf (domain.valid e inside).1 wire
  have children := NativeAnnRetainedLayer.retained_children (key := labelKey r) wf oldMate outside positive s
  have kept : move r e t = move u e' t := by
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
  obtain ⟨same,next⟩ := NativeCommCopiedLocal.rawMove_outside agree (domain.safe e inside)
  change (move r e s).1 = (move r e t).1 at same
  change AgreeOutside (Family p q) (move r e s).2 (move r e t).2 at next
  rw [kept] at same next
  exact match_layer same next children (domain.retained e d inside wire outside s) env

private theorem append (a : Skip m n s t) (b : Skip m k t u) : Skip m (n+k) s u := by
  induction a with
  | nil => simpa using b
  | next h _ ih => simpa only [Nat.add_right_comm] using Skip.next h (ih b)

/-- All internal feedback decreases the non-ignored p stack. The domain
must contain every selected P_i exit; no constant hop bound is assumed. -/
theorem normalize (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,false)) (ne : p ≠ q)
    (domain : ClosedDomain r bd f p q D) (inside : D e)
    (routed : route f e = some e') (agree : AgreeOutside (Family p q) s t)
    (env : List Nat) :
    ∃ n m pc qc, Skip (move r) n (e,s) pc ∧ Skip (move u) m (e',t) qc ∧
      Layer (move r) (move u) (Related f p q D) ⟨env,pc⟩ ⟨env,qc⟩ := by
  have live := active fire act
  have neq : (some p : Key) ≠ some q := fun eq => ne (Option.some.inj eq)
  have pSafe := positive_outside ne
  generalize size : (s (some p)).length = k
  induction k using Nat.strongRecOn generalizing s t e e' with
  | ind k ih =>
    have valid := domain.valid e inside
    have pSame := agree (some p) pSafe
    obtain ⟨d,wire⟩ := wire_exists wf valid.1
    rcases entry_classification wf live valid.1 valid.2 wire with outside | ⟨j,rfl⟩
    · exact ⟨0,0,(e,s),(e',t),.nil,.nil,retained_layer wf fire act domain inside routed wire outside agree env⟩
    · cases top : s (some p) with
      | nil =>
        obtain ⟨oldIn,principal,pos,neg,newIn,_,_,col⟩ :=
          NativeCommFrontAlignment.crossing_geometry wf fire act wire routed false
        obtain ⟨kp,kq,_,kc⟩ := NativeCommCopiedLocal.installed_keys fire act left right px qy false j
        have newTop : t (some p) = [] := pSame.symm.trans top
        have old := (NativeCommFrontRead.empty neq top j f.positiveId (f.before.nextId+(2+j.toNat))).1
        have new := (NativeCommFrontRead.empty neq newTop j f.positiveId (f.before.nextId+(2+j.toNat))).2
        have one : move r e s = (.follow (.port f.negativeId 0),push (some q) j s) := by
          simpa only [move,rawMove,oldIn,neg,Option.map_some,kq] using NativeAnnCorridor.enter (some q) j f.negativeId s
        have two : move r (.port f.negativeId 0) (push (some q) j s) = (.stuck,push (some q) j s) := by
          simpa only [move,rawMove,principal,pos,Option.map_some,kp] using old
        have zero : move u e' t = (.stuck,t) := by
          simpa only [move,rawMove,newIn,col,Option.map_some,kc] using new
        exact ⟨1,0,(.port f.negativeId 0,push (some q) j s),(e',t),
          .next one .nil,.nil,.stuck two zero⟩
      | cons i tail =>
        obtain ⟨oldIn,principal,pos,neg,newIn,grid,row,col⟩ :=
          NativeCommFrontAlignment.crossing_geometry wf fire act wire routed i
        obtain ⟨kp,kq,kr,kc⟩ := NativeCommCopiedLocal.installed_keys fire act left right px qy i j
        have newTop : t (some p) = i::tail := pSame.symm.trans top
        obtain ⟨one,two,three,four⟩ := NativeCommCopiedLocal.actions (option_apart ne) top newTop j
          f.positiveId f.negativeId (f.before.nextId+(2+j.toNat)) (f.before.nextId+i.toNat)
        let nextS := push (some q) j (setStack s (some p) tail)
        let nextT := push (some (.copy p i q)) j (setStack t (some p) tail)
        have old1 : move r e s = (.follow (.port f.negativeId 0),push (some q) j s) := by
          simpa only [move,rawMove,oldIn,neg,Option.map_some,kq] using one
        have old2 : move r (.port f.negativeId 0) (push (some q) j s) =
            (.follow (.port f.positiveId (slot i)),nextS) := by
          simpa only [move,rawMove,principal,pos,Option.map_some,kp] using two
        have new1 : move u e' t =
            (.follow (.port (f.before.nextId+(2+j.toNat)) (slot i)),setStack t (some p) tail) := by
          simpa only [move,rawMove,newIn,col,Option.map_some,kc] using three
        have new2 : move u (.port (f.before.nextId+(2+j.toNat)) (slot i)) (setStack t (some p) tail) =
            (.follow (.port (f.before.nextId+i.toNat) 0),nextT) := by
          simpa only [move,rawMove,grid,row,Option.map_some,kr] using four
        have nextInside := domain.crossing e j inside wire i
        have nextAgree : AgreeOutside (Family p q) nextS nextT := crossing_agrees agree i j tail
        have nextSize : (nextS (some p)).length = tail.length := by simp [nextS,push,setStack,neq]
        have small : tail.length < k := by rw [top] at size; simp only [List.length_cons] at size; omega
        obtain ⟨n,m,pc,qc,walkL,walkR,layer⟩ := ih tail.length small nextInside
          (NativeCommFrontRead.route_pos i) nextAgree nextSize
        have first : Skip (move r) 2 (e,s) (.port f.positiveId (slot i),nextS) :=
          .next (q := (.port f.negativeId 0,push (some q) j s)) old1 (.next old2 .nil)
        have second : Skip (move u) 2 (e',t) (.port (f.before.nextId+i.toNat) 0,nextT) :=
          .next (q := (.port (f.before.nextId+(2+j.toNat)) (slot i),setStack t (some p) tail))
            new1 (.next new2 .nil)
        exact ⟨2+n,2+m,pc,qc,append first walkL,append second walkR,layer⟩

/-- The relation needs only outside-family agreement, including after
retained negative fans write ignored keys. Domain closure and support are
premises about actual paths/actions, not about eventual decoded terms. -/
theorem alignment (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,false)) (ne : p ≠ q)
    (domain : ClosedDomain r bd f p q D) :
    Alignment (move r) (move u) (Related f p q D) := by
  rintro ⟨env,e,s⟩ ⟨env',e',t⟩ ⟨henv,agree,inside,routed⟩
  cases henv
  exact normalize wf fire act left right px qy ne domain inside routed agree env

/-- Conditional whole-root finite readback equivalence. Existence of a
closed safe domain containing root is required, not established for arbitrary
compiled states. No equality of final terms is among the premises. -/
theorem root_equiv (wf : r.net.WellFormed nativeSignature [.neg])
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,false)) (ne : p ≠ q)
    (domain : ClosedDomain r [.neg] f p q D) (root : D (.pin 0))
    (ctx : Context Key) :
    (∃ fuel, rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some term) ↔
    (∃ fuel, rawRead u.net (labelKey u) fuel [] ctx (.pin 0) = some term) := by
  exact NativeRelationalRead.iff_readable (alignment wf fire act left right px qy ne domain)
    (show Related f p q D ⟨[],.pin 0,ctx⟩ ⟨[],.pin 0,ctx⟩ from
      ⟨rfl,fun _ _ => rfl,root,rfl⟩)

/-- A stronger, graph-local sufficient condition: no retained positive fan
can consume any ignored key. Negative fans, including writes to that family,
are deliberately unrestricted. This property is not asserted for all sources. -/
def NoRetainedConsumers (r : RefState) (f : Frame) (p q : ForkKey) : Prop :=
  ∀ n, (n,.dupPos) ∈ r.net.nodes → n ≠ f.positiveId → n ≠ f.negativeId →
    ¬ Family p q (labelKey r n .dupPos)

/-- For this graph-local subclass, all valid negative entrances form a
closed safe domain. Both closure clauses follow from actual geometry. -/
theorem domain_of_no_consumers (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (excluded : NoRetainedConsumers r f p q) :
    ClosedDomain r bd f p q (Valid r.net bd f) := by
  have live := active fire act
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have childValid : ∀ e, Survivor r.net bd f.positiveId f.negativeId e → Valid r.net bd f e := by
    intro e h
    refine ⟨h.2,?_⟩
    intro eq
    subst e
    exact h.1.2 rfl
  refine ⟨fun _ h => h,?_,?_,?_⟩
  · intro e valid
    apply NativeCommCopiedLocal.safeNext_iff.mpr
    intro n mate lab
    obtain ⟨d,wire⟩ := wire_exists wf valid.1
    have hit := ReadbackSockets.mate_of_wire rg wire
    have eq : d = .port n 0 := Option.some.inj (hit.symm.trans mate)
    subst d
    rcases entry_classification wf live valid.1 valid.2 wire with outside | ⟨j,bad⟩
    · obtain ⟨tag,node,_⟩ := wire_flip wf valid.1 wire
      have same : tag = .dupPos := Option.some.inj ((ReadbackSockets.label_of_mem rg node).symm.trans lab)
      subst tag
      exact excluded n node outside.1 outside.2
    · have zero : 0 = slot j := (Endpoint.port.inj bad).2
      cases j <;> simp [slot] at zero
  · intro e d valid wire outside ctx
    have children := NativeAnnRetainedLayer.retained_children (key := labelKey r) wf
      (ReadbackSockets.mate_of_wire rg wire) outside (wire_flip wf valid.1 wire) ctx
    change Children (Valid r.net bd f) (move r e ctx).1
    change Children (Survivor r.net bd f.positiveId f.negativeId) (move r e ctx).1 at children
    cases v : (move r e ctx).1 with
    | abstraction n => exact childValid _ (by simpa only [v,Children] using children)
    | application fn arg =>
      change _ at children
      rw [v] at children
      exact ⟨childValid _ children.1,childValid _ children.2⟩
    | binder => trivial
    | follow ep => exact childValid _ (by simpa only [v,Children] using children)
    | stuck => trivial
  · intro _ _ _ _ i
    exact ⟨positive_aux_negative live i,fun eq => live.1 (Endpoint.port.inj eq).1⟩

/-- A directly stated sufficient subclass of real front=false COMM:
absence of retained positive consumers implies whole-root finite readback
equivalence. Arbitrary auxiliary feedback and arbitrary contexts are allowed. -/
theorem root_equiv_no_consumers (wf : r.net.WellFormed nativeSignature [.neg])
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,false)) (ne : p ≠ q)
    (excluded : NoRetainedConsumers r f p q) (ctx : Context Key) :
    (∃ fuel, rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some term) ↔
    (∃ fuel, rawRead u.net (labelKey u) fuel [] ctx (.pin 0) = some term) :=
  root_equiv wf fire act left right px qy ne (domain_of_no_consumers wf fire act excluded)
    ⟨rfl,by intro h; cases h⟩ ctx

end S8S10.PortOrigin.NativeCommCopiedDomain
