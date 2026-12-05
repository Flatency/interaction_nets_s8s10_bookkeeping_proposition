import S8S10.GuardedStack
import S8S10.NativeLamFanTrace

namespace S8S10.PortOrigin.NativeGuardedFanTrace
open GuardedStack (Op Runs summarize Denotes)
open NativeLamFanWord (run)
open NativeLamFanEvents (Event applyEvent)
open NativeLamFanTrace (Events)
open NativeBalancedFanRead (rawMove action setStack)

def forget : Op → Event
  | .idle => .idle
  | .push b => .push b
  | .pop _ => .pop

/-- A successful run fixes the actual head used by each pop. The lifted
word retains that guard instead of claiming transparency on other heads. -/
theorem exists_guard (hit : run word s = some t) :
    ∃ ops, ops.map forget = word ∧ Runs ops s t := by
  induction word generalizing s with
  | nil =>
    cases hit
    exact ⟨[],rfl,.nil⟩
  | cons op rest ih =>
    cases op with
    | idle =>
      obtain ⟨ops,eq,walk⟩ := ih (by simpa only [run,applyEvent,Option.bind_some] using hit)
      exact ⟨.idle::ops,by simp only [List.map_cons,forget,eq],.idle walk⟩
    | push b =>
      obtain ⟨ops,eq,walk⟩ := ih (by simpa only [run,applyEvent,Option.bind_some] using hit)
      exact ⟨.push b::ops,by simp only [List.map_cons,forget,eq],.push walk⟩
    | pop =>
      cases s with
      | nil => simp [run,applyEvent] at hit
      | cons b tail =>
        obtain ⟨ops,eq,walk⟩ := ih (by simpa only [run,applyEvent,Option.bind_some] using hit)
        exact ⟨.pop b::ops,by simp only [List.map_cons,forget,eq],.pop walk⟩

/-- An actual finite reader path admits a guarded summary for a chosen
key. This preserves the given joint itinerary; it asserts neither the
existence of another itinerary nor semantic preservation by a rewrite. -/
theorem summarize_path [DecidableEq K] {key : Nat → Tag → K}
    (path : Events g key target p owners word z) :
    ∃ ops, ops.map forget = word ∧
      Denotes (summarize ops) (p.cursor.2 target) (z.cursor.2 target) := by
  obtain ⟨ops,eq,walk⟩ := exists_guard path.effect
  exact ⟨ops,eq,(GuardedStack.summarize_spec _ _ _).mpr walk⟩

/-- The bit used to guard a positive pop is precisely the bit selected
by its actual physical readback port. -/
theorem pop_socket [DecidableEq K] {key : Nat → Tag → K} {ctx : FanContext.Context K}
    (mate : Readback.mate g e = some (.port n 0))
    (tag : Readback.label g n = some .dupPos) (named : key n .dupPos = target)
    (stack : ctx target = b :: tail) :
    rawMove g key e ctx =
      (.follow (.port n (if b then 2 else 1)),setStack ctx target tail) := by
  simp only [rawMove,mate,tag,Option.map_some,named,action,stack]

open NativeRelationalRead (Point reposition under)
open FanContext (Context push)

def appendTails (ctx tails : Context K) : Context K := fun k => ctx k ++ tails k

private theorem append_push [DecidableEq K] (ctx tails : Context K) (key : K) (b : Bool) :
    push key b (appendTails ctx tails) = appendTails (push key b ctx) tails := by
  funext k
  by_cases h : k = key <;> simp [push,appendTails,h]

private theorem append_set [DecidableEq K] (ctx tails : Context K) (key : K) (s : List Bool) :
    setStack (appendTails ctx tails) key (s ++ tails key) = appendTails (setStack ctx key s) tails := by
  funext k
  by_cases h : k = key <;> simp [setStack,appendTails,h]

private theorem action_append [DecidableEq K] (ctx tails : Context K)
    (live : (action (some (tag,k)) n slot ctx).1 ≠ .stuck) :
    action (some (tag,k)) n slot (appendTails ctx tails) =
      ((action (some (tag,k)) n slot ctx).1,appendTails (action (some (tag,k)) n slot ctx).2 tails) := by
  cases tag <;> rcases slot with _ | _ | _ | slot <;> try rfl
  · simp [action,append_push]
  · simp [action,append_push]
  · cases top : ctx k with
    | nil => exact (live (by simp [action,top])).elim
    | cons b s =>
      have more : appendTails ctx tails k = b :: (s ++ tails k) := by simp [appendTails,top]
      simp [action,more,top,append_set]

/-- Old tails can be extended independently at every key at once. The
actual non-stuck layer still reaches its exact view, not only its
projection on one stack. No claim is made about old stuck layers. -/
theorem move_append [DecidableEq K] {key : Nat → Tag → K}
    (move : rawMove g key e ctx = (view,next)) (live : view ≠ .stuck) (tails : Context K) :
    rawMove g key e (appendTails ctx tails) = (view,appendTails next tails) := by
  obtain ⟨n,slot,tag,mate,label⟩ := NativeLamObservedGeometry.raw_nonstuck move live
  have lookup : action (some (tag,key n tag)) n slot ctx = (view,next) := by
    simpa only [rawMove,mate,label,Option.map_some] using move
  simpa only [rawMove,mate,label,Option.map_some,lookup] using
    action_append ctx tails (tag := tag) (k := key n tag) (n := n) (slot := slot)
      (by simpa only [lookup] using live)

def appendPoint (p : Point K) (tails : Context K) : Point K :=
  ⟨p.env,(p.cursor.1,appendTails p.cursor.2 tails)⟩

/-- The one observed itinerary, with all application choices and lambda
owners left intact, replays after uniformly extending older stack tails. -/
theorem path_append [DecidableEq K] {key : Nat → Tag → K}
    (path : NativeLamReadTrace.Trace (rawMove g key) p owners z) (tails : Context K) :
    NativeLamReadTrace.Trace (rawMove g key) (appendPoint p tails) owners (appendPoint z tails) := by
  induction path with
  | refl => exact .refl
  | follow move _ ih => exact .follow (move_append move (by intro h; cases h) tails) ih
  | lam move _ ih => exact .lam (move_append move (by intro h; cases h) tails) ih
  | app_fn move _ ih => exact .app_fn (move_append move (by intro h; cases h) tails) ih
  | app_arg move _ ih => exact .app_arg (move_append move (by intro h; cases h) tails) ih

/-- A complete successful read tree survives appending older tails at
all keys simultaneously. Both APP branches get the parent's same
context. No syntax, owner, binder index or fuel is changed. -/
theorem read_append [DecidableEq K] {key : Nat → Tag → K}
    (hit : NativeBalancedFanRead.rawRead g key fuel env ctx e = some t)
    (tails : Context K) :
    NativeBalancedFanRead.rawRead g key fuel env (appendTails ctx tails) e = some t := by
  induction fuel generalizing env ctx e t with
  | zero => cases hit
  | succ k ih =>
    rcases step : rawMove g key e ctx with ⟨view,next⟩
    have seen : view ≠ .stuck := by
      intro stuck
      subst view
      simp [NativeBalancedFanRead.decode,step] at hit
    have moved := move_append step seen tails
    simp only [NativeBalancedFanRead.decode.eq_2,step] at hit
    simp only [NativeBalancedFanRead.decode.eq_2,moved]
    cases view with
    | stuck => contradiction
    | binder n => exact hit
    | follow p => exact ih hit
    | abstraction n =>
      obtain ⟨body,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact Option.map_eq_some_iff.mpr ⟨body,ih read,rfl⟩
    | application f a =>
      obtain ⟨fn,fnRead,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,argRead,rfl⟩ := Option.map_eq_some_iff.mp rest
      exact Option.bind_eq_some_iff.mpr ⟨fn,ih fnRead,Option.map_eq_some_iff.mpr ⟨arg,ih argRead,rfl⟩⟩

end S8S10.PortOrigin.NativeGuardedFanTrace
