import S8S10.NativeCommFrontRead
import S8S10.NativeRetainedFanKeyStability

/-! Local front=false COMM transport with an ordered witness for one copied
q-family. No whole-root correspondence or source reachability is asserted. -/
namespace S8S10.PortOrigin.NativeCommCopiedLocal

open FanContext (Context push)
open NativeBalancedFanRead (action setStack rawMove)
open NativeReadCorridorTransfer (Skip)
open NativeRetainedFanNames (record labelKey)
open NativeAnnCorridor (slot)
open LampingReadbackConstruction (ForkKey fork)
open CommInstalledPorts (comm patch)

abbrev Word := List (Bool × Bool)
def bits (h : Word) : List Bool := h.map Prod.snd

def byRow (row : Bool) : Word → List Bool
  | [] => []
  | (i,b) :: h => if i = row then b :: byRow row h else byRow row h

/-- The proof witness retains cross-row LIFO order. Row projection alone
cannot reconstruct the old q stack. -/
theorem partition_collision :
    byRow false [(false,false),(true,true)] = byRow false [(true,true),(false,false)] ∧
    byRow true [(false,false),(true,true)] = byRow true [(true,true),(false,false)] ∧
    bits [(false,false),(true,true)] ≠ bits [(true,true),(false,false)] := by decide

def orderedPop (row : Bool) : Word → Option (Bool × Word)
  | [] => none
  | (i,b) :: h => if i = row then some (b,h) else none

theorem discharge (row bit : Bool) (h : Word) :
    orderedPop row ((row,bit)::h) = some (bit,h) ∧
    bits ((row,bit)::h) = bit :: bits h ∧
    byRow row ((row,bit)::h) = bit :: byRow row h := by
  simp [orderedPop,bits,byRow]

/-- A deeper row has a local head even when it is not allowed to consume
the head of the old q stream. The actual reader does not enforce this guard. -/
theorem overtaking : byRow true [(false,false),(true,true)] = [true] ∧
    orderedPop true [(false,false),(true,true)] = none ∧
    (bits [(false,false),(true,true)]).head? = some false := by decide

def Apart [DecidableEq K] (p q : K) (c : Bool → K) : Prop :=
  p ≠ q ∧ (∀ i, c i ≠ p) ∧ (∀ i, c i ≠ q) ∧ c false ≠ c true

private def weight : ForkKey → Nat
  | .input _ => 1
  | .copy p _ q => weight p + weight q + 1

theorem copy_apart (ne : p ≠ q) : Apart p q (fun i => ForkKey.copy p i q) := by
  refine ⟨ne,?_,?_,?_⟩
  · intro i eq
    have h := congrArg weight eq
    simp only [weight] at h
    omega
  · intro i eq
    have h := congrArg weight eq
    simp only [weight] at h
    omega
  · intro eq
    have h : false = true := (ForkKey.copy.inj eq).2.1
    cases h

/-- Residual backgrounds at q and copied keys are retained explicitly;
the newly transported pending bits form a prefix above each background. -/
def oldView [DecidableEq K] (p q : K) (base : Context K) (ps : List Bool) (h : Word) : Context K :=
  setStack (setStack base p ps) q (bits h ++ base q)

def newView [DecidableEq K] (p : K) (c : Bool → K)
    (base : Context K) (ps : List Bool) (h : Word) : Context K :=
  setStack (setStack (setStack base p ps) (c false) (byRow false h ++ base (c false)))
    (c true) (byRow true h ++ base (c true))

/-- One crossing adds the chosen row and incoming arm to the *front* of
one common ordered word. This is not equality of the executable contexts. -/
theorem reencode [DecidableEq K] (apart : Apart p q c)
    (base : Context K) (h : Word) (i j : Bool) (tail : List Bool) :
    push q j (setStack (oldView p q base (i::tail) h) p tail) =
      oldView p q base tail ((i,j)::h) ∧
    push (c i) j (setStack (newView p c base (i::tail) h) p tail) =
      newView p c base tail ((i,j)::h) := by
  obtain ⟨pq,cp,cq,rows⟩ := apart
  have cp0 := cp false
  have cp1 := cp true
  have cq0 := cq false
  have cq1 := cq true
  constructor
  · funext k
    by_cases hp : k = p <;> by_cases hq : k = q <;>
      simp_all [oldView,bits,push,setStack]
  · cases i <;> funext k <;>
      by_cases hp : k = p <;> by_cases h0 : k = c false <;> by_cases h1 : k = c true <;>
      simp_all [newView,byRow,push,setStack]

/-- Tree-level interpretation of the actual COMM slots for front=false. -/
theorem fork_slots_false (left : fork x = some (p,front))
    (right : fork y = some (q,false)) (i j : Bool) :
    fork (.output comm i.toNat x y) = some (.copy p i q,false) ∧
    fork (.output comm (2+j.toNat) x y) = some (p,true) := by
  cases i <;> cases j <;> simp [fork,comm,actionOf,left,right]

/-- Actual action equations, for potentially different incoming contexts.
The ghost reencoding law supplies a relation on the two resulting stacks. -/
theorem actions [DecidableEq K] {p q : K} {c : Bool → K}
    {s t : Context K} (apart : Apart p q c)
    (oldTop : s p = i::tailS) (newTop : t p = i::tailT)
    (j : Bool) (oldPos oldNeg column row : Nat) :
    action (some (.dupNeg,q)) oldNeg (slot j) s = (.follow (.port oldNeg 0),push q j s) ∧
    action (some (.dupPos,p)) oldPos 0 (push q j s) =
      (.follow (.port oldPos (slot i)),push q j (setStack s p tailS)) ∧
    action (some (.dupPos,p)) column 0 t =
      (.follow (.port column (slot i)),setStack t p tailT) ∧
    action (some (.dupNeg,c i)) row (slot j) (setStack t p tailT) =
      (.follow (.port row 0),push (c i) j (setStack t p tailT)) := by
  refine ⟨NativeAnnCorridor.enter q j oldNeg s,?_,NativeCommFrontRead.pop newTop column,
    NativeAnnCorridor.enter (c i) j row _⟩
  rw [NativeCommFrontRead.pop (by simpa [push,apart.1] using oldTop),NativeCommFrontRead.set_push apart.1]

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
    (px : fork x = some (p,front)) (qy : fork y = some (q,false)) (i j : Bool) :
    labelKey r f.positiveId .dupPos = some p ∧
    labelKey r f.negativeId .dupNeg = some q ∧
    labelKey u (f.before.nextId+i.toNat) .dupNeg = some (.copy p i q) ∧
    labelKey u (f.before.nextId+(2+j.toNat)) .dupPos = some p := by
  have row := record_born fire act left right (CommInstalledPorts.slots i j).1
  have col := record_born fire act left right (CommInstalledPorts.slots i j).2
  obtain ⟨rowKey,colKey⟩ := fork_slots_false px qy i j
  simp only [labelKey,LampingReadbackConstruction.nativeFan,beq_self_eq_true,
    Bool.or_true,Bool.true_or,ite_true,NativeRetainedFanNames.key,left,right,row,col,
    Option.bind_some,px,qy,rowKey,colKey,Option.map_some]
  trivial


/-- Actual installed keys are used on both sides. The contexts differ: the
new row pushes to copy p i q, rather than q. Geometry is precisely that of
NativeCommFrontRead.geometry, shared with its front=true crossing. -/
theorem crossing (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,false)) (ne : p ≠ q)
    (entry : r.net.HasWire e (.port f.negativeId (slot j)))
    (away : e.away f.positiveId f.negativeId)
    (oldTop : s (some p) = i :: tailS) (newTop : t (some p) = i :: tailT) :
    Patch.routes false i j = [.grid j i] ∧
    Skip (rawMove r.net (labelKey r)) 2 (e,s)
      (.port f.positiveId (slot i),push (some q) j (setStack s (some p) tailS)) ∧
    Skip (rawMove u.net (labelKey u)) 2 (e,t)
      (.port (f.before.nextId+i.toNat) 0,
        push (some (.copy p i q)) j (setStack t (some p) tailT)) ∧
    FanNativeWires.route .dupPos f.positiveId f.negativeId f.before.nextId
      (.port f.positiveId (slot i)) = some (.port (f.before.nextId+i.toNat) 0) := by
  obtain ⟨oldEntry,principal,pos,neg,newEntry,grid,row,col⟩ :=
    NativeCommFrontRead.geometry wf fire act entry away i
  obtain ⟨kp,kq,kr,kc⟩ := installed_keys fire act left right px qy i j
  have apart : Apart (some p) (some q) (fun i => some (.copy p i q)) := by
    obtain ⟨pq,cp,cq,cc⟩ := copy_apart ne
    exact ⟨fun eq => pq (Option.some.inj eq),
      fun i eq => cp i (Option.some.inj eq), fun i eq => cq i (Option.some.inj eq),
      fun eq => cc (Option.some.inj eq)⟩
  obtain ⟨one,two,three,four⟩ := actions apart oldTop newTop j
    f.positiveId f.negativeId (f.before.nextId+(2+j.toNat)) (f.before.nextId+i.toNat)
  have old1 : rawMove r.net (labelKey r) e s =
      (.follow (.port f.negativeId 0),push (some q) j s) := by
    simpa only [rawMove,oldEntry,neg,Option.map_some,kq] using one
  have old2 : rawMove r.net (labelKey r) (.port f.negativeId 0) (push (some q) j s) =
      (.follow (.port f.positiveId (slot i)),push (some q) j (setStack s (some p) tailS)) := by
    simpa only [rawMove,principal,pos,Option.map_some,kp] using two
  have new1 : rawMove u.net (labelKey u) e t =
      (.follow (.port (f.before.nextId+(2+j.toNat)) (slot i)),setStack t (some p) tailT) := by
    simpa only [rawMove,newEntry,col,Option.map_some,kc] using three
  have new2 : rawMove u.net (labelKey u)
      (.port (f.before.nextId+(2+j.toNat)) (slot i)) (setStack t (some p) tailT) =
      (.follow (.port (f.before.nextId+i.toNat) 0),
        push (some (.copy p i q)) j (setStack t (some p) tailT)) := by
    simpa only [rawMove,grid,row,Option.map_some,kr] using four
  exact ⟨Patch.routes_comm i j,
    .next (q := (.port f.negativeId 0,push (some q) j s)) old1 (.next old2 .nil),
    .next (q := (.port (f.before.nextId+(2+j.toNat)) (slot i),setStack t (some p) tailT))
      new1 (.next new2 .nil),NativeCommFrontRead.route_pos i⟩

/-- One real crossing extends the same ordered witness on both sides.
The two contexts need not be pointwise equal. This is only a local theorem. -/
theorem crossing_word (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,false)) (ne : p ≠ q)
    (entry : r.net.HasWire e (.port f.negativeId (slot j)))
    (away : e.away f.positiveId f.negativeId)
    (base : Context (Option ForkKey)) (h : Word) (i : Bool) (tail : List Bool) :
    Skip (rawMove r.net (labelKey r)) 2
      (e,oldView (some p) (some q) base (i::tail) h)
      (.port f.positiveId (slot i),oldView (some p) (some q) base tail ((i,j)::h)) ∧
    Skip (rawMove u.net (labelKey u)) 2
      (e,newView (some p) (fun b => some (.copy p b q)) base (i::tail) h)
      (.port (f.before.nextId+i.toNat) 0,
        newView (some p) (fun b => some (.copy p b q)) base tail ((i,j)::h)) := by
  obtain ⟨pq,cp,cq,cc⟩ := copy_apart ne
  have apart : Apart (some p) (some q) (fun i => some (.copy p i q)) :=
    ⟨fun eq => pq (Option.some.inj eq), fun i eq => cp i (Option.some.inj eq),
      fun i eq => cq i (Option.some.inj eq), fun eq => cc (Option.some.inj eq)⟩
  have oldTop : oldView (some p) (some q) base (i::tail) h (some p) = i::tail := by
    simp [oldView,setStack,ne]
  have newTop : newView (some p) (fun b => some (.copy p b q)) base (i::tail) h (some p) = i::tail := by
    have h0 := cp false
    have h1 := cp true
    simp [newView,setStack,Ne.symm h0,Ne.symm h1]
  obtain ⟨_,old,new,_⟩ := crossing wf fire act left right px qy ne entry away oldTop newTop
  obtain ⟨oldEq,newEq⟩ := reencode apart base h i j tail
  exact ⟨oldEq ▸ old,newEq ▸ new⟩

/-- Agreement away from the keys whose representation has changed. -/
def AgreeOutside (family : K → Prop) (s t : Context K) : Prop :=
  ∀ k, ¬ family k → s k = t k

def Family (p q : ForkKey) (k : Option ForkKey) : Prop :=
  k = some q ∨ k = some (.copy p false q) ∨ k = some (.copy p true q)

theorem views_agree (p q : ForkKey) (base : Context (Option ForkKey))
    (ps : List Bool) (h : Word) :
    AgreeOutside (Family p q) (oldView (some p) (some q) base ps h)
      (newView (some p) (fun b => some (.copy p b q)) base ps h) := by
  intro k outside
  have hq : k ≠ some q := fun eq => outside (.inl eq)
  have h0 : k ≠ some (.copy p false q) := fun eq => outside (.inr (.inl eq))
  have h1 : k ≠ some (.copy p true q) := fun eq => outside (.inr (.inr eq))
  simp [oldView,newView,setStack,hq,h0,h1]

/-- A syntactic test at the actual next action. Negative fans only push;
only a positive principal can inspect a family stack to select an exit. -/
def SafeAction (family : K → Prop) (entry : Option (Tag × K)) (slot : Nat) : Prop :=
  match entry, slot with
  | some (.dupPos,k),0 => ¬ family k
  | _,_ => True

private theorem push_agrees [DecidableEq K] (agree : AgreeOutside family s t) (key : K) (b : Bool) :
    AgreeOutside family (push key b s) (push key b t) := by
  intro k hk
  have hit := agree k hk
  by_cases eq : k = key <;> simp_all [push]

private theorem set_agrees [DecidableEq K] (agree : AgreeOutside family s t) (key : K) (bs : List Bool) :
    AgreeOutside family (setStack s key bs) (setStack t key bs) := by
  intro k hk
  by_cases eq : k = key <;> simp [setStack,eq,agree k hk]

/-- An executable action under this support exclusion takes the same view,
and its resulting contexts continue to agree outside the family. This
says nothing about preserving the stronger ordered-word representation. -/
theorem action_outside [DecidableEq K] {s t : Context K}
    {entry : Option (Tag × K)} {slot : Nat}
    (agree : AgreeOutside family s t) (safe : SafeAction family entry slot) (n : Nat) :
    (action entry n slot s).1 = (action entry n slot t).1 ∧
    AgreeOutside family (action entry n slot s).2 (action entry n slot t).2 := by
  cases entry with
  | none => exact ⟨rfl,agree⟩
  | some entry =>
    rcases entry with ⟨tag,key⟩
    cases tag <;> rcases slot with _ | (_ | (_ | slot)) <;>
      simp only [SafeAction] at safe <;>
      simp only [action] <;> try exact ⟨True.intro,agree⟩
    all_goals try exact ⟨True.intro,push_agrees agree key false⟩
    all_goals try exact ⟨True.intro,push_agrees agree key true⟩
    · rw [agree key safe]
      cases h : t key with
      | nil => exact ⟨rfl,agree⟩
      | cons b bs => exact ⟨rfl,set_agrees agree key bs⟩

/-- This reads the actual physical mate and actual public key, not a
chosen row of the ghost word. It is a local support premise, not claimed
for all compiled states or paths. -/
def SafeNext (g : Net Tag) (key : Nat → Tag → K) (family : K → Prop) (e : Endpoint) : Prop :=
  match Readback.mate g e with
  | some (.port n slot) => SafeAction family ((Readback.label g n).map fun tag => (tag,key n tag)) slot
  | _ => True

/-- Exact specification of what the support test excludes. -/
theorem safeNext_iff : SafeNext g key family e ↔
    ∀ n, Readback.mate g e = some (.port n 0) →
      Readback.label g n = some .dupPos → ¬ family (key n .dupPos) := by
  unfold SafeNext
  cases mate : Readback.mate g e with
  | none => simp
  | some ep =>
    cases ep with
    | pin n => simp
    | port n slot =>
      cases lab : Readback.label g n with
      | none => simp [lab,SafeAction]
      | some tag =>
        cases slot <;> cases tag <;> simp [lab,SafeAction]

/-- Same-net continuation with unequal contexts is safe only under an
actual next-consumer exclusion (which can fail at q or a copied key). -/
theorem rawMove_outside [DecidableEq K] {s t : Context K}
    (agree : AgreeOutside family s t) (safe : SafeNext g key family e) :
    (rawMove g key e s).1 = (rawMove g key e t).1 ∧
    AgreeOutside family (rawMove g key e s).2 (rawMove g key e t).2 := by
  unfold rawMove
  cases mate : Readback.mate g e with
  | none => exact ⟨rfl,agree⟩
  | some ep =>
    cases ep with
    | pin n => exact ⟨rfl,agree⟩
    | port n slot =>
      exact action_outside agree (by simpa [SafeNext,mate] using safe) n

/-- When the routed exit meets a retained positive principal, both actual
nets consult the SAME retained key. Thus family exclusion is a concrete
condition on that resident; introducing an ordered word cannot enforce it.
In particular, a retained q or copy p b q consumer fails this test. -/
theorem retained_successor_support (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (wire : r.net.HasWire (.port f.positiveId (slot i)) (.port n 0))
    (node : (n,.dupPos) ∈ r.net.nodes)
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId) (p q : ForkKey) :
    (SafeNext r.net (labelKey r) (Family p q) (.port f.positiveId (slot i)) ↔
      ¬ Family p q (labelKey r n .dupPos)) ∧
    (SafeNext u.net (labelKey u) (Family p q) (.port (f.before.nextId+i.toNat) 0) ↔
      ¬ Family p q (labelKey r n .dupPos)) := by
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have rh := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  have oldMate := ReadbackSockets.mate_of_wire rg wire
  have routed : FanNativeWires.route .dupPos f.positiveId f.negativeId f.before.nextId
      (.port n 0) = some (.port n 0) := by simp [FanNativeWires.route,hp,hn]
  have newMate := ReadbackSockets.mate_of_wire rh
    (NativeCommFrontRead.installed_route wf fire act wire (NativeCommFrontRead.route_pos i) routed)
  have newNode : (n,.dupPos) ∈ u.net.nodes := by
    rw [(CommInstalledPorts.after_fire fire act).2.1]
    exact contract_retains_node node hp hn
  have oldTag := ReadbackSockets.label_of_mem rg node
  have newTag := ReadbackSockets.label_of_mem rh newNode
  simp [SafeNext,SafeAction,oldMate,newMate,oldTag,newTag,
    NativeRetainedFanNames.labelKey_survives fire node hp hn]

end S8S10.PortOrigin.NativeCommCopiedLocal
