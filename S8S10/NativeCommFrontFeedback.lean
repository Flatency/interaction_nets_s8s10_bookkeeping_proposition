import S8S10.NativeCommFrontRead

/-! Finite, stack-indexed traversal of the actual P0--N0 COMM feedback
channel. This does not assign a uniform hop bound or cover front=false. -/
namespace S8S10.PortOrigin.NativeCommFrontFeedback

open FanContext (Context push)
open NativeBalancedFanRead (rawMove rawRead setStack)
open NativeReadCorridorTransfer (Move Skip)
open NativeAnnCorridor (slot)
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey fork)
open CommInstalledPorts (comm)

private theorem append (a : Skip m n s t) (b : Skip m k t u) : Skip m (n+k) s u := by
  induction a with
  | nil => simpa using b
  | next h rest ih => simpa only [Nat.add_right_comm] using Skip.next h (ih b)

/-- A channel feeds its false exit back to its false entrance. A true
positive-stack bit leaves the channel. Every crossing consumes one bit. -/
def Channel [DecidableEq K] (m : Move K) (entry : Bool → Endpoint)
    (exit : Endpoint) (p q : K) : Prop :=
  ∀ j i (ctx : Context K) tail, ctx p = i :: tail →
    Skip m 2 (entry j,ctx)
      ((if i then exit else entry false),push q j (setStack ctx p tail))

/-- Complete final context: remove the consumed positive prefix, and
record the external entrance followed by all feedback entrances at q. -/
def finish [DecidableEq K] (p q : K) (n : Nat) (j : Bool)
    (ctx : Context K) (tail : List Bool) : Context K :=
  setStack (setStack ctx p tail) q (List.replicate n false ++ j :: ctx q)

private theorem finish_zero [DecidableEq K] {p q : K} (ne : p ≠ q)
    (j : Bool) (ctx : Context K) (tail : List Bool) :
    finish p q 0 j ctx tail = push q j (setStack ctx p tail) := by
  funext k
  by_cases h : k = q <;> simp [finish,push,setStack,h,Ne.symm ne]

private theorem finish_step [DecidableEq K] {p q : K} (ne : p ≠ q)
    (n : Nat) (j : Bool) (ctx : Context K) (rest tail : List Bool) :
    finish p q n false (push q j (setStack ctx p rest)) tail =
      finish p q (n+1) j ctx tail := by
  funext k
  by_cases hp : k = p <;> by_cases hq : k = q <;>
    simp_all [finish,push,setStack,List.replicate_succ]
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] using ih

/-- No uniform bound is used: 0^n1 traverses exactly n+1 two-hop
crossings, and produces the stated complete final context. -/
theorem drain [DecidableEq K] {p q : K} (ne : p ≠ q)
    (channel : Channel m entry exit p q) (n : Nat) (j : Bool)
    (top : ctx p = List.replicate n false ++ true :: tail) :
    Skip m (2*(n+1)) (entry j,ctx) (exit,finish p q n j ctx tail) := by
  induction n generalizing j ctx with
  | zero =>
    simpa only [finish_zero ne,List.replicate_zero,List.nil_append] using channel j true ctx tail top
  | succ n ih =>
    have first := channel j false ctx (List.replicate n false ++ true :: tail)
      (by simpa only [List.replicate_succ,List.cons_append] using top)
    have next : (push q j (setStack ctx p (List.replicate n false ++ true :: tail))) p =
        List.replicate n false ++ true :: tail := by simp [push,setStack,ne]
    have rest := ih false next
    have both := append first rest
    simpa only [finish_step ne,Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using both

/-- Any finite read traversing this channel is exactly a read of its exit
with the computed context; the fuel offset depends on the stack prefix. -/
theorem drain_read [DecidableEq K] {p q : K} (ne : p ≠ q)
    (channel : Channel m entry exit p q) (n : Nat) (j : Bool)
    (top : ctx p = List.replicate n false ++ true :: tail) (fuel : Nat) (env : List Nat) :
    NativeReadCorridorTransfer.read m (fuel+2*(n+1)) env ctx (entry j) =
      NativeReadCorridorTransfer.read m fuel env (finish p q n j ctx tail) exit :=
  (drain ne channel n j top).add fuel env


/-- false is the feedback entrance, true the original exterior entrance. -/
def oldEntry (f : Frame) (e : Endpoint) (j : Bool) : Endpoint :=
  if j then e else .port f.positiveId 1

def newEntry (f : Frame) (e : Endpoint) (j : Bool) : Endpoint :=
  if j then e else .port (f.before.nextId+0) 0

private theorem lookup_mem {xs : List (Nat × Tag)} (hit : xs.lookup n = some tag) :
    (n,tag) ∈ xs := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
  simp

/-- The actual old P0--N0 wire becomes a row-0/column-0 principal link.
Together with the installed grid this supplies both channels, using the
public retained keys. The channel laws are derived, not postulated. -/
theorem channels (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,true)) (ne : p ≠ q)
    (entry : r.net.HasWire e (.port f.negativeId 2))
    (away : e.away f.positiveId f.negativeId)
    (feedback : r.net.HasWire (.port f.positiveId 1) (.port f.negativeId 1)) :
    Channel (rawMove r.net (labelKey r)) (oldEntry f e) (.port f.positiveId 2) (some p) (some q) ∧
    Channel (rawMove u.net (labelKey u)) (newEntry f e) (.port (f.before.nextId+1) 0) (some p) (some q) := by
  have live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .dupPos .dupNeg := by
    have h : ActiveAt nativeSignature r.net f.positiveId f.negativeId
        f.action.positive f.action.negative := by cases fire; assumption
    simpa only [act,comm,actionOf] using h
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have rh := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  have loop := NativeCommFrontRead.installed_route wf fire act feedback
    (NativeCommFrontRead.route_pos false) (show FanNativeWires.route .dupPos
      f.positiveId f.negativeId f.before.nextId (.port f.negativeId 1) =
        some (.port (f.before.nextId+2) 0) by simp [FanNativeWires.route,Ne.symm live.1])
  obtain ⟨outer,principal,pos,neg,newOuter,_,_,_⟩ :=
    NativeCommFrontRead.geometry wf fire act (j := true) entry away false
  have both (j i : Bool) (ctx : Context (Option ForkKey)) (tail : List Bool)
      (top : ctx (some p) = i :: tail) :
      Skip (rawMove r.net (labelKey r)) 2 (oldEntry f e j,ctx)
        (.port f.positiveId (slot i),push (some q) j (setStack ctx (some p) tail)) ∧
      Skip (rawMove u.net (labelKey u)) 2 (newEntry f e j,ctx)
        (.port (f.before.nextId+i.toNat) 0,push (some q) j (setStack ctx (some p) tail)) := by
    have oldIn : Readback.mate r.net (oldEntry f e j) = some (.port f.negativeId (slot j)) := by
      cases j
      · exact ReadbackSockets.mate_of_wire rg feedback
      · exact outer
    have newIn : Readback.mate u.net (newEntry f e j) = some (.port (f.before.nextId+(2+j.toNat)) 0) := by
      cases j
      · exact ReadbackSockets.mate_of_wire rh loop
      · exact newOuter
    have wire := (CommInstalledPorts.installed_wire fire act i j).symm
    have width (b : Bool) : 1+b.toNat = slot b := by cases b <;> rfl
    rw [width,width] at wire
    have grid := ReadbackSockets.mate_of_wire rh wire
    obtain ⟨row,col⟩ := CommInstalledPorts.installed_slots fire act i j
    have rowTag := ReadbackSockets.label_of_mem rh (lookup_mem row)
    have colTag := ReadbackSockets.label_of_mem rh (lookup_mem col)
    obtain ⟨kp,kq,kr,kc⟩ := NativeCommFrontRead.installed_keys fire act left right px qy i j
    obtain ⟨one,two,three,four⟩ := NativeCommFrontRead.exchange (K := Option ForkKey)
      (fun eq => ne (Option.some.inj eq)) top j f.positiveId f.negativeId
        (f.before.nextId+(2+j.toNat)) (f.before.nextId+i.toNat)
    have old1 : rawMove r.net (labelKey r) (oldEntry f e j) ctx =
        (.follow (.port f.negativeId 0),push (some q) j ctx) := by
      simpa only [rawMove,oldIn,neg,Option.map_some,kq] using one
    have old2 : rawMove r.net (labelKey r) (.port f.negativeId 0) (push (some q) j ctx) =
        (.follow (.port f.positiveId (slot i)),push (some q) j (setStack ctx (some p) tail)) := by
      simpa only [rawMove,principal,pos,Option.map_some,kp] using two
    have new1 : rawMove u.net (labelKey u) (newEntry f e j) ctx =
        (.follow (.port (f.before.nextId+(2+j.toNat)) (slot i)),setStack ctx (some p) tail) := by
      simpa only [rawMove,newIn,colTag,Option.map_some,kc] using three
    have new2 : rawMove u.net (labelKey u)
        (.port (f.before.nextId+(2+j.toNat)) (slot i)) (setStack ctx (some p) tail) =
        (.follow (.port (f.before.nextId+i.toNat) 0),push (some q) j (setStack ctx (some p) tail)) := by
      simpa only [rawMove,grid,rowTag,Option.map_some,kr] using four
    exact ⟨.next (q := (.port f.negativeId 0,push (some q) j ctx)) old1 (.next old2 .nil),
      .next (q := (.port (f.before.nextId+(2+j.toNat)) (slot i),setStack ctx (some p) tail))
        new1 (.next new2 .nil)⟩
  constructor <;> intro j i ctx tail top
  · have h := (both j i ctx tail top).1
    cases i <;> exact h
  · have h := (both j i ctx tail top).2
    cases i <;> exact h

/-- Arbitrarily many feedback crossings of a genuine COMM have the same
complete final stack and corresponding P1 interfaces. -/
theorem feedback_crossing (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,true)) (ne : p ≠ q)
    (entry : r.net.HasWire e (.port f.negativeId 2))
    (away : e.away f.positiveId f.negativeId)
    (feedback : r.net.HasWire (.port f.positiveId 1) (.port f.negativeId 1))
    (n : Nat) (top : ctx (some p) = List.replicate n false ++ true :: tail) :
    Skip (rawMove r.net (labelKey r)) (2*(n+1)) (e,ctx)
      (.port f.positiveId 2,finish (some p) (some q) n true ctx tail) ∧
    Skip (rawMove u.net (labelKey u)) (2*(n+1)) (e,ctx)
      (.port (f.before.nextId+1) 0,finish (some p) (some q) n true ctx tail) ∧
    FanNativeWires.route .dupPos f.positiveId f.negativeId f.before.nextId
      (.port f.positiveId 2) = some (.port (f.before.nextId+1) 0) := by
  obtain ⟨old,new⟩ := channels wf fire act left right px qy ne entry away feedback
  have neq : (some p : Option ForkKey) ≠ some q := fun eq => ne (Option.some.inj eq)
  exact ⟨drain neq old n true top,drain neq new n true top,NativeCommFrontRead.route_pos true⟩


/-- Empty-key blocking for both entrances of a feedback channel. -/
def Blocks (m : Move K) (entry : Bool → Endpoint) (p : K) : Prop :=
  ∀ j (ctx : Context K), ctx p = [] → ∀ fuel env,
    NativeReadCorridorTransfer.read m fuel env ctx (entry j) = none

/-- A finite all-false stack is consumed along feedback, then blocks.
This includes reads with insufficient fuel for the remaining crossings. -/
theorem exhaust [DecidableEq K] {p q : K} (ne : p ≠ q)
    (channel : Channel m entry exit p q) (blocked : Blocks m entry p)
    (n : Nat) (j : Bool) (top : ctx p = List.replicate n false) (fuel : Nat) (env : List Nat) :
    NativeReadCorridorTransfer.read m fuel env ctx (entry j) = none := by
  induction n generalizing j ctx fuel with
  | zero => exact blocked j ctx top fuel env
  | succ n ih =>
    have path := channel j false ctx (List.replicate n false)
      (by simpa only [List.replicate_succ] using top)
    have next : (push q j (setStack ctx p (List.replicate n false))) p = List.replicate n false := by
      simp [push,setStack,ne]
    cases hit : NativeReadCorridorTransfer.read m fuel env ctx (entry j) with
    | none => rfl
    | some t =>
      obtain ⟨rest,_,answer⟩ := path.consume hit
      change NativeReadCorridorTransfer.read m rest env
        (push q j (setStack ctx p (List.replicate n false))) (entry false) = some t at answer
      rw [ih false next rest] at answer
      contradiction

/-- Blocking is derived from the old principal wire and the real installed
column entrance. The negative push cannot replenish the distinct p key. -/
theorem blocks (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,true)) (ne : p ≠ q)
    (entry : r.net.HasWire e (.port f.negativeId 2))
    (away : e.away f.positiveId f.negativeId)
    (feedback : r.net.HasWire (.port f.positiveId 1) (.port f.negativeId 1)) :
    Blocks (rawMove r.net (labelKey r)) (oldEntry f e) (some p) ∧
    Blocks (rawMove u.net (labelKey u)) (newEntry f e) (some p) := by
  have live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .dupPos .dupNeg := by
    have h : ActiveAt nativeSignature r.net f.positiveId f.negativeId
        f.action.positive f.action.negative := by cases fire; assumption
    simpa only [act,comm,actionOf] using h
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have rh := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  have loop := NativeCommFrontRead.installed_route wf fire act feedback
    (NativeCommFrontRead.route_pos false) (show FanNativeWires.route .dupPos
      f.positiveId f.negativeId f.before.nextId (.port f.negativeId 1) =
        some (.port (f.before.nextId+2) 0) by simp [FanNativeWires.route,Ne.symm live.1])
  obtain ⟨outer,principal,pos,neg,newOuter,_,_,_⟩ :=
    NativeCommFrontRead.geometry wf fire act (j := true) entry away false
  have both (j : Bool) (ctx : Context (Option ForkKey)) (nil : ctx (some p) = []) (fuel : Nat) (env : List Nat) :
      rawRead r.net (labelKey r) fuel env ctx (oldEntry f e j) = none ∧
      rawRead u.net (labelKey u) fuel env ctx (newEntry f e j) = none := by
    have oldIn : Readback.mate r.net (oldEntry f e j) = some (.port f.negativeId (slot j)) := by
      cases j
      · exact ReadbackSockets.mate_of_wire rg feedback
      · exact outer
    have newIn : Readback.mate u.net (newEntry f e j) = some (.port (f.before.nextId+(2+j.toNat)) 0) := by
      cases j
      · exact ReadbackSockets.mate_of_wire rh loop
      · exact newOuter
    have colTag := ReadbackSockets.label_of_mem rh
      (lookup_mem (CommInstalledPorts.installed_slots fire act false j).2)
    obtain ⟨kp,kq,_,kc⟩ := NativeCommFrontRead.installed_keys fire act left right px qy false j
    have neq : (some p : Option ForkKey) ≠ some q := fun eq => ne (Option.some.inj eq)
    obtain ⟨old,new⟩ := NativeCommFrontRead.empty neq nil j f.positiveId (f.before.nextId+(2+j.toNat))
    have one : rawMove r.net (labelKey r) (oldEntry f e j) ctx =
        (.follow (.port f.negativeId 0),push (some q) j ctx) := by
      simpa only [rawMove,oldIn,neg,Option.map_some,kq] using NativeAnnCorridor.enter (some q) j f.negativeId ctx
    have two : rawMove r.net (labelKey r) (.port f.negativeId 0) (push (some q) j ctx) =
        (.stuck,push (some q) j ctx) := by
      simpa only [rawMove,principal,pos,Option.map_some,kp] using old
    have zero : rawMove u.net (labelKey u) (newEntry f e j) ctx = (.stuck,ctx) := by
      simpa only [rawMove,newIn,colTag,Option.map_some,kc] using new
    cases fuel with
    | zero => exact ⟨rfl,rfl⟩
    | succ k =>
      constructor
      · cases k <;> simp only [rawRead,NativeBalancedFanRead.decode,one,two]
      · simp only [rawRead,NativeBalancedFanRead.decode,zero]
  exact ⟨fun j ctx nil fuel env => (both j ctx nil fuel env).1,
    fun j ctx nil fuel env => (both j ctx nil fuel env).2⟩

private theorem bits_cases (bits : List Bool) :
    (∃ n, bits = List.replicate n false) ∨
    (∃ n tail, bits = List.replicate n false ++ true :: tail) := by
  induction bits with
  | nil => exact .inl ⟨0,rfl⟩
  | cons b bs ih =>
    cases b
    · rcases ih with ⟨n,h⟩ | ⟨n,tail,h⟩
      · exact .inl ⟨n+1,by simp [List.replicate_succ,h]⟩
      · exact .inr ⟨n+1,tail,by simp [List.replicate_succ,h]⟩
    · exact .inr ⟨0,bs,rfl⟩

/-- Complete finite-stack outcome for this actual single-feedback shape:
either both readers block for all fuel, or both reach the corresponding
P1 exit with the same full context. Counts remain stack-dependent. This
classifies the local channel only, not its recursive exterior read. -/
theorem outcome (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,true)) (ne : p ≠ q)
    (entry : r.net.HasWire e (.port f.negativeId 2))
    (away : e.away f.positiveId f.negativeId)
    (feedback : r.net.HasWire (.port f.positiveId 1) (.port f.negativeId 1))
    (ctx : Context (Option ForkKey)) :
    (∀ fuel env, rawRead r.net (labelKey r) fuel env ctx e = none ∧
      rawRead u.net (labelKey u) fuel env ctx e = none) ∨
    (∃ n tail, ctx (some p) = List.replicate n false ++ true :: tail ∧
      Skip (rawMove r.net (labelKey r)) (2*(n+1)) (e,ctx)
        (.port f.positiveId 2,finish (some p) (some q) n true ctx tail) ∧
      Skip (rawMove u.net (labelKey u)) (2*(n+1)) (e,ctx)
        (.port (f.before.nextId+1) 0,finish (some p) (some q) n true ctx tail)) := by
  rcases bits_cases (ctx (some p)) with ⟨n,top⟩ | ⟨n,tail,top⟩
  · obtain ⟨old,new⟩ := channels wf fire act left right px qy ne entry away feedback
    obtain ⟨stopOld,stopNew⟩ := blocks wf fire act left right px qy ne entry away feedback
    have neq : (some p : Option ForkKey) ≠ some q := fun eq => ne (Option.some.inj eq)
    exact .inl fun fuel env => ⟨exhaust neq old stopOld n true top fuel env,
      exhaust neq new stopNew n true top fuel env⟩
  · obtain ⟨old,new,_⟩ := feedback_crossing wf fire act left right px qy ne entry away feedback n top
    exact .inr ⟨n,tail,top,old,new⟩

end S8S10.PortOrigin.NativeCommFrontFeedback
