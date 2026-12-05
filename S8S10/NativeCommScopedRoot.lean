import S8S10.NativeCommCopiedDomain
import S8S10.NativeCommFrontAlignment

/-! Whole-root front=false COMM readback with protected same-key consumers.
Actual push/pop scopes are handled as finite Skip paths ending at a follow
layer, so arbitrarily many or cyclic scopes need no normalization bound. -/
namespace S8S10.PortOrigin.NativeCommScopedRoot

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
open NativeCommFrontAlignment (Key route Valid)
open CommInstalledPorts (comm)

/-- Explicit key interface for the actual COMM installer. The public-key
wrapper below derives this interface from recovered producer records. -/
structure Keys (r u : RefState) (f : Frame) (oldKey newKey : Nat → Tag → Key)
    (p q : ForkKey) : Prop where
  positive : oldKey f.positiveId .dupPos = some p
  negative : oldKey f.negativeId .dupNeg = some q
  row : ∀ i : Bool, newKey (f.before.nextId+i.toNat) .dupNeg = some (.copy p i q)
  column : ∀ j : Bool, newKey (f.before.nextId+(2+j.toNat)) .dupPos = some p
  retained : ∀ n tag, (n,tag) ∈ r.net.nodes → n ≠ f.positiveId → n ≠ f.negativeId →
    newKey n tag = oldKey n tag

/-- Physical retained same-key scope, with its post-pop entrance in D. -/
def Scope (r : RefState) (f : Frame) (key : Nat → Tag → Key)
    (D : Endpoint → Prop) (e : Endpoint) : Prop :=
  ∃ pos neg b, (pos,.dupPos) ∈ r.net.nodes ∧ (neg,.dupNeg) ∈ r.net.nodes ∧
    (pos ≠ f.positiveId ∧ pos ≠ f.negativeId) ∧
    (neg ≠ f.positiveId ∧ neg ≠ f.negativeId) ∧
    r.net.HasWire e (.port neg (slot b)) ∧
    r.net.HasWire (.port neg 0) (.port pos 0) ∧
    key pos .dupPos = key neg .dupNeg ∧ D (.port pos (slot b))

/-- Ordinary safe layers OR actual retained push/pop scopes. A scope is
not required to exclude q or its copied keys from its positive consumer. -/
structure ScopedDomain (r : RefState) (bd : List Polarity) (f : Frame)
    (key : Nat → Tag → Key) (p q : ForkKey) (D : Endpoint → Prop) : Prop where
  valid : ∀ e, D e → Valid r.net bd f e
  retained : ∀ e d, D e → r.net.HasWire e d → d.away f.positiveId f.negativeId →
    (SafeNext r.net key (Family p q) e ∧ ∀ ctx, Children D (rawMove r.net key e ctx).1) ∨
      Scope r f key D e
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

private theorem match_layer {r u : RefState}
    (same : (rawMove r.net oldKey e s).1 = (rawMove u.net newKey e' t).1)
    (agree : AgreeOutside (Family p q) (rawMove r.net oldKey e s).2 (rawMove u.net newKey e' t).2)
    (children : Children (Survivor r.net bd f.positiveId f.negativeId) (rawMove r.net oldKey e s).1)
    (closed : Children D (rawMove r.net oldKey e s).1) (env : List Nat) :
    Layer (rawMove r.net oldKey) (rawMove u.net newKey) (Related f p q D) ⟨env,e,s⟩ ⟨env,e',t⟩ := by
  rcases left : rawMove r.net oldKey e s with ⟨v,c⟩
  rcases right : rawMove u.net newKey e' t with ⟨w,d⟩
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
    (keys : Keys r u f oldKey newKey p q)
    (valid : Valid r.net bd f e) (safe : SafeNext r.net oldKey (Family p q) e)
    (closed : ∀ ctx, Children D (rawMove r.net oldKey e ctx).1)
    (routed : route f e = some e') (wire : r.net.HasWire e d)
    (outside : d.away f.positiveId f.negativeId)
    (agree : AgreeOutside (Family p q) s t) (env : List Nat) :
    Layer (rawMove r.net oldKey) (rawMove u.net newKey) (Related f p q D) ⟨env,e,s⟩ ⟨env,e',t⟩ := by
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have rh := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  have oldMate := ReadbackSockets.mate_of_wire rg wire
  have newMate := ReadbackSockets.mate_of_wire rh
    (NativeCommFrontRead.installed_route wf fire act wire routed (route_away outside))
  have positive := wire_flip wf valid.1 wire
  have children := NativeAnnRetainedLayer.retained_children (key := oldKey) wf oldMate outside positive s
  have kept : rawMove r.net oldKey e t = rawMove u.net newKey e' t := by
    cases d with
    | pin => simp [rawMove,oldMate,newMate]
    | port n k =>
      obtain ⟨tag,node,_⟩ := positive
      have oldTag := ReadbackSockets.label_of_mem rg node
      have newNode : (n,tag) ∈ u.net.nodes := by
        rw [(CommInstalledPorts.after_fire fire act).2.1]
        exact contract_retains_node node outside.1 outside.2
      have newTag := ReadbackSockets.label_of_mem rh newNode
      simp only [rawMove,oldMate,newMate,oldTag,newTag,Option.map_some,
        keys.retained n tag node outside.1 outside.2]
  obtain ⟨same,next⟩ := NativeCommCopiedLocal.rawMove_outside agree safe
  change (rawMove r.net oldKey e s).1 = (rawMove r.net oldKey e t).1 at same
  change AgreeOutside (Family p q) (rawMove r.net oldKey e s).2 (rawMove r.net oldKey e t).2 at next
  rw [kept] at same next
  exact match_layer same next children (closed s) env

private theorem raw_scope (entry : Readback.mate g e = some (.port neg (slot b)))
    (principal : Readback.mate g (.port neg 0) = some (.port pos 0))
    (positive : Readback.label g pos = some .dupPos) (negative : Readback.label g neg = some .dupNeg)
    (same : key pos .dupPos = key neg .dupNeg) (ctx : Context Key) :
    Skip (rawMove g key) 2 (e,ctx) (.port pos (slot b),ctx) := by
  have first : rawMove g key e ctx = (.follow (.port neg 0),push (key neg .dupNeg) b ctx) := by
    simpa only [rawMove,entry,negative,Option.map_some] using NativeAnnCorridor.enter (key neg .dupNeg) b neg ctx
  have second : rawMove g key (.port neg 0) (push (key neg .dupNeg) b ctx) =
      (.follow (.port pos (slot b)),ctx) := by
    simpa only [rawMove,principal,positive,Option.map_some,same] using NativeAnnCorridor.exit (key neg .dupNeg) b pos ctx
  exact .next (q := (.port neg 0,push (key neg .dupNeg) b ctx)) first (.next second .nil)

private theorem peel (walk : Skip m 2 s t) :
    ∃ c, Skip m 1 s c ∧ m c.1 c.2 = (.follow t.1,t.2) := by
  cases walk with
  | next first rest =>
    cases rest with
    | next second done =>
      cases done
      exact ⟨_,.next first .nil,second⟩

/-- Skip the push, expose the matching pop as a follow layer. Repeated or
cyclic scopes do not require normalization to a later syntax layer. -/
theorem scope_layer (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (keys : Keys r u f oldKey newKey p q) (scope : Scope r f oldKey D e)
    (routed : route f e = some e') (agree : AgreeOutside (Family p q) s t) (env : List Nat) :
    ∃ pc qc, Skip (rawMove r.net oldKey) 1 (e,s) pc ∧ Skip (rawMove u.net newKey) 1 (e',t) qc ∧
      Layer (rawMove r.net oldKey) (rawMove u.net newKey) (Related f p q D) ⟨env,pc⟩ ⟨env,qc⟩ := by
  obtain ⟨pos,neg,b,posNode,negNode,posAway,negAway,entry,principal,same,exitD⟩ := scope
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have rh := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  have newEntry := NativeCommFrontRead.installed_route wf fire act entry routed (route_away negAway)
  have newPrincipal := NativeCommFrontRead.installed_route wf fire act principal (route_away negAway) (route_away posAway)
  have newPos : (pos,.dupPos) ∈ u.net.nodes := by
    rw [(CommInstalledPorts.after_fire fire act).2.1]
    exact contract_retains_node posNode posAway.1 posAway.2
  have newNeg : (neg,.dupNeg) ∈ u.net.nodes := by
    rw [(CommInstalledPorts.after_fire fire act).2.1]
    exact contract_retains_node negNode negAway.1 negAway.2
  have newSame : newKey pos .dupPos = newKey neg .dupNeg := by
    rw [keys.retained pos .dupPos posNode posAway.1 posAway.2,
      keys.retained neg .dupNeg negNode negAway.1 negAway.2]
    exact same
  obtain ⟨pc,walkL,stepL⟩ := peel (raw_scope (ReadbackSockets.mate_of_wire rg entry)
    (ReadbackSockets.mate_of_wire rg principal) (ReadbackSockets.label_of_mem rg posNode)
    (ReadbackSockets.label_of_mem rg negNode) same s)
  obtain ⟨qc,walkR,stepR⟩ := peel (raw_scope (ReadbackSockets.mate_of_wire rh newEntry)
    (ReadbackSockets.mate_of_wire rh newPrincipal) (ReadbackSockets.label_of_mem rh newPos)
    (ReadbackSockets.label_of_mem rh newNeg) newSame t)
  exact ⟨pc,qc,walkL,walkR,.follow stepL stepR ⟨rfl,agree,exitD,route_away posAway⟩⟩

private theorem append (a : Skip m n s t) (b : Skip m k t u) : Skip m (n+k) s u := by
  induction a with
  | nil => simpa using b
  | next h _ ih => simpa only [Nat.add_right_comm] using Skip.next h (ih b)

/-- All internal feedback decreases the non-ignored p stack. The domain
must contain every selected P_i exit; no constant hop bound is assumed. -/
theorem normalize (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (keys : Keys r u f oldKey newKey p q) (ne : p ≠ q)
    (domain : ScopedDomain r bd f oldKey p q D) (inside : D e)
    (routed : route f e = some e') (agree : AgreeOutside (Family p q) s t)
    (env : List Nat) :
    ∃ n m pc qc, Skip (rawMove r.net oldKey) n (e,s) pc ∧ Skip (rawMove u.net newKey) m (e',t) qc ∧
      Layer (rawMove r.net oldKey) (rawMove u.net newKey) (Related f p q D) ⟨env,pc⟩ ⟨env,qc⟩ := by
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
    · rcases domain.retained e d inside wire outside with ⟨safe,closed⟩ | scope
      · exact ⟨0,0,(e,s),(e',t),.nil,.nil,retained_layer wf fire act keys valid safe closed routed wire outside agree env⟩
      · obtain ⟨pc,qc,walkL,walkR,layer⟩ := scope_layer wf fire act keys scope routed agree env
        exact ⟨1,1,pc,qc,walkL,walkR,layer⟩
    · cases top : s (some p) with
      | nil =>
        obtain ⟨oldIn,principal,pos,neg,newIn,_,_,col⟩ :=
          NativeCommFrontAlignment.crossing_geometry wf fire act wire routed false
        obtain ⟨kp,kq,_,kc⟩ := (show _ ∧ _ ∧ _ ∧ _ from ⟨keys.positive,keys.negative,keys.row false,keys.column j⟩)
        have newTop : t (some p) = [] := pSame.symm.trans top
        have old := (NativeCommFrontRead.empty neq top j f.positiveId (f.before.nextId+(2+j.toNat))).1
        have new := (NativeCommFrontRead.empty neq newTop j f.positiveId (f.before.nextId+(2+j.toNat))).2
        have one : rawMove r.net oldKey e s = (.follow (.port f.negativeId 0),push (some q) j s) := by
          simpa only [rawMove,oldIn,neg,Option.map_some,kq] using NativeAnnCorridor.enter (some q) j f.negativeId s
        have two : rawMove r.net oldKey (.port f.negativeId 0) (push (some q) j s) = (.stuck,push (some q) j s) := by
          simpa only [rawMove,principal,pos,Option.map_some,kp] using old
        have zero : rawMove u.net newKey e' t = (.stuck,t) := by
          simpa only [rawMove,newIn,col,Option.map_some,kc] using new
        exact ⟨1,0,(.port f.negativeId 0,push (some q) j s),(e',t),
          .next one .nil,.nil,.stuck two zero⟩
      | cons i tail =>
        obtain ⟨oldIn,principal,pos,neg,newIn,grid,row,col⟩ :=
          NativeCommFrontAlignment.crossing_geometry wf fire act wire routed i
        obtain ⟨kp,kq,kr,kc⟩ := (show _ ∧ _ ∧ _ ∧ _ from ⟨keys.positive,keys.negative,keys.row i,keys.column j⟩)
        have newTop : t (some p) = i::tail := pSame.symm.trans top
        obtain ⟨one,two,three,four⟩ := NativeCommCopiedLocal.actions (option_apart ne) top newTop j
          f.positiveId f.negativeId (f.before.nextId+(2+j.toNat)) (f.before.nextId+i.toNat)
        let nextS := push (some q) j (setStack s (some p) tail)
        let nextT := push (some (.copy p i q)) j (setStack t (some p) tail)
        have old1 : rawMove r.net oldKey e s = (.follow (.port f.negativeId 0),push (some q) j s) := by
          simpa only [rawMove,oldIn,neg,Option.map_some,kq] using one
        have old2 : rawMove r.net oldKey (.port f.negativeId 0) (push (some q) j s) =
            (.follow (.port f.positiveId (slot i)),nextS) := by
          simpa only [rawMove,principal,pos,Option.map_some,kp] using two
        have new1 : rawMove u.net newKey e' t =
            (.follow (.port (f.before.nextId+(2+j.toNat)) (slot i)),setStack t (some p) tail) := by
          simpa only [rawMove,newIn,col,Option.map_some,kc] using three
        have new2 : rawMove u.net newKey (.port (f.before.nextId+(2+j.toNat)) (slot i)) (setStack t (some p) tail) =
            (.follow (.port (f.before.nextId+i.toNat) 0),nextT) := by
          simpa only [rawMove,grid,row,Option.map_some,kr] using four
        have nextInside := domain.crossing e j inside wire i
        have nextAgree : AgreeOutside (Family p q) nextS nextT := crossing_agrees agree i j tail
        have nextSize : (nextS (some p)).length = tail.length := by simp [nextS,push,setStack,neq]
        have small : tail.length < k := by rw [top] at size; simp only [List.length_cons] at size; omega
        obtain ⟨n,m,pc,qc,walkL,walkR,layer⟩ := ih tail.length small nextInside
          (NativeCommFrontRead.route_pos i) nextAgree nextSize
        have first : Skip (rawMove r.net oldKey) 2 (e,s) (.port f.positiveId (slot i),nextS) :=
          .next (q := (.port f.negativeId 0,push (some q) j s)) old1 (.next old2 .nil)
        have second : Skip (rawMove u.net newKey) 2 (e',t) (.port (f.before.nextId+i.toNat) 0,nextT) :=
          .next (q := (.port (f.before.nextId+(2+j.toNat)) (slot i),setStack t (some p) tail))
            new1 (.next new2 .nil)
        exact ⟨2+n,2+m,pc,qc,append first walkL,append second walkR,layer⟩

/-- The relation needs only outside-family agreement, including after
retained negative fans write ignored keys. Domain closure and support are
premises about actual paths/actions, not about eventual decoded terms. -/
theorem alignment (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (keys : Keys r u f oldKey newKey p q) (ne : p ≠ q)
    (domain : ScopedDomain r bd f oldKey p q D) :
    Alignment (rawMove r.net oldKey) (rawMove u.net newKey) (Related f p q D) := by
  rintro ⟨env,e,s⟩ ⟨env',e',t⟩ ⟨henv,agree,inside,routed⟩
  cases henv
  exact normalize wf fire act keys ne domain inside routed agree env

/-- Conditional whole-root finite readback equivalence. Existence of a
closed safe domain containing root is required, not established for arbitrary
compiled states. No equality of final terms is among the premises. -/
theorem keyed_root_equiv (wf : r.net.WellFormed nativeSignature [.neg])
    (fire : RefFire o r f u) (act : f.action = comm)
    (keys : Keys r u f oldKey newKey p q) (ne : p ≠ q)
    (domain : ScopedDomain r [.neg] f oldKey p q D) (root : D (.pin 0))
    (ctx : Context Key) :
    (∃ fuel, rawRead r.net (oldKey) fuel [] ctx (.pin 0) = some term) ↔
    (∃ fuel, rawRead u.net (newKey) fuel [] ctx (.pin 0) = some term) := by
  exact NativeRelationalRead.iff_readable (alignment wf fire act keys ne domain)
    (show Related f p q D ⟨[],.pin 0,ctx⟩ ⟨[],.pin 0,ctx⟩ from
      ⟨rfl,fun _ _ => rfl,root,rfl⟩)


/-- Every previous exclusion-only closed domain is a scoped domain. -/
theorem of_closed (domain : NativeCommCopiedDomain.ClosedDomain r bd f p q D) :
    ScopedDomain r bd f (labelKey r) p q D :=
  ⟨domain.valid,fun e d inside wire away => .inl
    ⟨domain.safe e inside,domain.retained e d inside wire away⟩,domain.crossing⟩

/-- The public producer-key interpretation satisfies the explicit interface;
no arbitrary installed annotations are assumed in the public theorem. -/
theorem actual_keys (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,false)) :
    Keys r u f (labelKey r) (labelKey u) p q := by
  have old := NativeCommCopiedLocal.installed_keys fire act left right px qy false false
  refine ⟨old.1,old.2.1,?_,?_,?_⟩
  · intro i
    exact (NativeCommCopiedLocal.installed_keys fire act left right px qy i false).2.2.1
  · intro j
    exact (NativeCommCopiedLocal.installed_keys fire act left right px qy false j).2.2.2
  · intro n tag node hp hn
    exact NativeRetainedFanNames.labelKey_survives fire node hp hn

/-- Actual public-key whole-root theorem with retained scopes admitted inside
the root support domain, including consumers of q and copy(p,i,q). -/
theorem root_equiv (wf : r.net.WellFormed nativeSignature [.neg])
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,false)) (ne : p ≠ q)
    (domain : ScopedDomain r [.neg] f (labelKey r) p q D) (root : D (.pin 0))
    (ctx : Context Key) :
    (∃ fuel, rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some term) ↔
    (∃ fuel, rawRead u.net (labelKey u) fuel [] ctx (.pin 0) = some term) :=
  keyed_root_equiv wf fire act (actual_keys fire act left right px qy) ne domain root ctx

end S8S10.PortOrigin.NativeCommScopedRoot
