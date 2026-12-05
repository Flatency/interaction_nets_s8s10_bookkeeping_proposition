import S8S10.NativeKeyedPrefixDemand
import S8S10.NativeKeyedBodyHeads

namespace S8S10.PortOrigin.NativeKeyedStackEffects

/-- Selected physical stack edits. At a positive fan the selected bit is
part of the edit: a different incoming bit does not replay the same path. -/
inductive Edit where
  | push (bit : Bool)
  | pop (bit : Bool)
  deriving DecidableEq

def run : List Edit → List Bool → Option (List Bool)
  | [],st => some st
  | .push bit :: es,st => run es (bit::st)
  | .pop _ :: _,[] => none
  | .pop b :: es,head::st => if b = head then run es st else none

/-- Delete a specified concrete prefix, leaving the unobserved tail. -/
def remove : List Bool → List Bool → Option (List Bool)
  | [],st => some st
  | _::_,[] => none
  | b::p,d::st => if b = d then remove p st else none

structure Effect where
  consume : List Bool
  produce : List Bool
  deriving DecidableEq

def Effect.apply (e : Effect) (st : List Bool) : Option (List Bool) :=
  (remove e.consume st).map (e.produce ++ ·)

/-- The exact partial action of this chosen path is specified by two
finite prefixes: require consume and replace it with produce. The
normal form need not be a permissible runtime BK representation. -/
def normalize : List Edit → Option Effect
  | [] => some ⟨[],[]⟩
  | op::rest => (normalize rest).bind fun effect =>
    match op,effect.consume with
    | .pop b,_ => some ⟨b :: effect.consume,effect.produce⟩
    | .push b,[] => some ⟨[],effect.produce ++ [b]⟩
    | .push b,c::tail => if c = b then some ⟨tail,effect.produce⟩ else none

theorem run_normalized (es : List Edit) (st : List Bool) :
    run es st = (normalize es).bind (·.apply st) := by
  induction es generalizing st with
  | nil => simp [run,normalize,Effect.apply,remove]
  | cons op es ih =>
    cases h : normalize es with
    | none =>
      cases op with
      | push b => simp [run,ih,normalize,h]
      | pop b => cases st <;> simp [run,ih,normalize,h]
    | some effect =>
      cases op with
      | push b =>
        cases effect with
        | mk consume produce =>
          cases consume with
          | nil => simp [run,ih,normalize,h,Effect.apply,remove]
          | cons c tail =>
            by_cases eq : c = b <;> simp [run,ih,normalize,h,Effect.apply,remove,eq]
      | pop b =>
        cases st with
        | nil => simp [run,normalize,h,Effect.apply,remove]
        | cons head st =>
          by_cases eq : b = head <;> simp [run,ih,normalize,h,Effect.apply,remove,eq]

theorem remove_iff (pre st tail : List Bool) :
    remove pre st = some tail ↔ st = pre ++ tail := by
  induction pre generalizing st with
  | nil => simp [remove]
  | cons b pre ih =>
    cases st with
    | nil => simp [remove]
    | cons c st =>
      by_cases eq : b = c
      · subst c; simp [remove,ih]
      · have neq : c ≠ b := Ne.symm eq
        simp [remove,eq,neq]

/-- In an actual successful execution the two prefixes share exactly the
same untested tail. -/
theorem run_iff (es : List Edit) (st out : List Bool) :
    run es st = some out ↔
      ∃ e tail, normalize es = some e ∧ st = e.consume ++ tail ∧ out = e.produce ++ tail := by
  rw [run_normalized]
  constructor
  · intro hit
    obtain ⟨e,norm,done⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨tail,strip,rfl⟩ := Option.map_eq_some_iff.mp done
    exact ⟨e,tail,norm,(remove_iff _ _ _).mp strip,rfl⟩
  · rintro ⟨e,tail,norm,input,rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨e,norm,
      Option.map_eq_some_iff.mpr ⟨tail,(remove_iff _ _ _).mpr input,rfl⟩⟩


theorem run_append (first last : List Edit) (st : List Bool) :
    run (first ++ last) st = (run first st).bind (run last) := by
  induction first generalizing st with
  | nil => rfl
  | cons op first ih =>
    cases op with
    | push b => exact ih _
    | pop b =>
      cases st with
      | nil => rfl
      | cons a st =>
        by_cases ok : b = a <;> simp [run,ok,ih]

/-- Comparing just the two explicit changed prefixes is necessary and
sufficient for preserving a demanded prefix uniformly in the unseen
tail. No facts about the history of that tail are needed. -/
theorem uniform_prefix_iff (depth : Nat) (a b : List Bool) :
    (∀ tail, (a++tail).take depth = (b++tail).take depth) ↔ a.take depth = b.take depth := by
  constructor
  · intro uniform
    simpa using uniform []
  · intro equal tail
    have len : min depth a.length = min depth b.length := by
      simpa using congrArg List.length equal
    have lenDrop : depth-a.length = depth-b.length := by omega
    simp only [List.take_append,equal,lenDrop]

open NativeBalancedFanRead (rawMove setStack)
open FanContext (Context)

/-- The actual physical stack edit at this cursor, viewed at one key.
A failed pop performs no edit. Neither variables nor lambda frames
alter these Boolean stacks. -/
def editAt [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (name : K)
    (e : Endpoint) (ctx : Context K) : Option Edit :=
  match Readback.mate g e with
  | some (.port n s) =>
    match Readback.label g n,s with
    | some .dupNeg,1 => if name = key n .dupNeg then some (.push false) else none
    | some .dupNeg,2 => if name = key n .dupNeg then some (.push true) else none
    | some .dupPos,0 => if name = key n .dupPos then (ctx name).head?.map Edit.pop else none
    | _,_ => none
  | _ => none

theorem step_edit [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (name : K)
    (e : Endpoint) (ctx : Context K) :
    run (editAt g key name e ctx).toList (ctx name) = some ((rawMove g key e ctx).2 name) := by
  cases mate : Readback.mate g e with
  | none => simp [editAt,rawMove,mate,run]
  | some ep =>
    cases ep with
    | pin => simp [editAt,rawMove,mate,run]
    | port n s =>
      cases tag : Readback.label g n with
      | none =>
        rcases s with _|_|_|s <;>
          simp [editAt,rawMove,mate,tag,run,NativeBalancedFanRead.action]
      | some t =>
        cases t <;> rcases s with _|_|_|s <;>
          simp only [editAt,rawMove,mate,tag,Option.map_some,
            NativeBalancedFanRead.action,Option.toList_none,run] <;> try rfl
        case some.port.some.dupNeg.succ.zero =>
          by_cases hit : name = key n .dupNeg <;> simp [hit,run,FanContext.push]
        case some.port.some.dupNeg.succ.succ.zero =>
          by_cases hit : name = key n .dupNeg <;> simp [hit,run,FanContext.push]
        case some.port.some.dupPos.zero =>
          by_cases hit : name = key n .dupPos
          · subst name
            cases stack : ctx (key n .dupPos) <;> simp [stack,run,setStack]
          · cases stack : ctx (key n .dupPos) <;> simp [hit,run,setStack]

/-- Only children visited by the finite keyed reader are admitted to a
path. On applications both children get the returned context of the
same actual parent step. -/
inductive Child : Readback.View → Endpoint → Prop where
  | lam : Child (.abstraction n) (.port n 2)
  | fn : Child (.application f a) f
  | arg : Child (.application f a) a
  | follow : Child (.follow e) e

/-- An actual path and exactly the list of edits observed at one key.
This is proof instrumentation; the runtime does not execute this list. -/
inductive PathEdits [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (name : K) :
    Context K → Endpoint → Context K → Endpoint → List Edit → Prop where
  | here : PathEdits g key name ctx e ctx e []
  | next (view : rawMove g key e ctx = (layer,nt)) (child : Child layer q)
      (tail : PathEdits g key name nt q targetCtx target es) :
      PathEdits g key name ctx e targetCtx target ((editAt g key name e ctx).toList ++ es)

theorem PathEdits.exact [DecidableEq K] {key : Nat → Tag → K}
    (path : PathEdits g key name ctx e targetCtx target es) :
    run es (ctx name) = some (targetCtx name) := by
  induction path with
  | here => rfl
  | next view _ _ ih =>
    rw [run_append,step_edit,view,Option.bind_some]
    exact ih

/-- Extract the real edits along a currently unfolding lexical descendant
path. Environments don't change stack edit classification. -/
theorem of_descendant [DecidableEq K] {key : Nat → Tag → K}
    (path : NativeKeyedBodyHeads.Descends (rawMove g key) env ctx e targetEnv targetCtx target)
    (name : K) : ∃ es, PathEdits g key name ctx e targetCtx target es := by
  induction path with
  | here => exact ⟨[],.here⟩
  | lam view _ ih =>
    obtain ⟨es,edits⟩ := ih
    exact ⟨_,.next view .lam edits⟩
  | fn view _ ih =>
    obtain ⟨es,edits⟩ := ih
    exact ⟨_,.next view .fn edits⟩
  | arg view _ ih =>
    obtain ⟨es,edits⟩ := ih
    exact ⟨_,.next view .arg edits⟩
  | follow view _ ih =>
    obtain ⟨es,edits⟩ := ih
    exact ⟨_,.next view .follow edits⟩

/-- If the actual path replaces only an observationally invisible part
of each argument stack, the previous beta argument's finite Compatible
predicate follows. This is sufficient and tail-independent, and does
not assert that arbitrary actual binder return paths have this effect. -/
theorem compatible_of_uniform [DecidableEq K] {key : Nat → Tag → K}
    (check : ∀ name, ∃ es effect,
      PathEdits g key name ctx sourceCtxCursor targetCtx targetCtxCursor es ∧
      normalize es = some effect ∧
      let d := NativeKeyedPrefixDemand.demand g key fuel ctx argument name
      effect.consume.take d = effect.produce.take d) :
    NativeKeyedBetaBody.Compatible (rawMove g key) fuel ctx targetCtx argument := by
  apply NativeKeyedPrefixDemand.compatible
  intro name
  obtain ⟨es,effect,path,norm,good⟩ := check name
  obtain ⟨e,tail,actual,entry,leave⟩ := (run_iff es _ _).mp path.exact
  have eq := Option.some.inj (norm.symm.trans actual)
  subst e
  have untouched := (uniform_prefix_iff _ _ _).mpr good tail
  simpa only [entry,leave] using untouched


/-- For an actual descendant, the precise compatibility test may also
use the tail of its actual input. This is an iff for old fixed-graph
compatibility. Uniform prefix equality is an independently checkable
sufficient case that never inspects that tail. -/
theorem compatible_at_descendant_iff [DecidableEq K] {key : Nat → Tag → K}
    (path : NativeKeyedBodyHeads.Descends (rawMove g key) env ctx startPoint targetEnv targetCtx target) :
    NativeKeyedBetaBody.Compatible (rawMove g key) fuel ctx targetCtx argument ↔
    ∀ name, ∃ es effect tail,
      PathEdits g key name ctx startPoint targetCtx target es ∧ normalize es = some effect ∧
      ctx name = effect.consume ++ tail ∧
      let d := NativeKeyedPrefixDemand.demand g key fuel ctx argument name
      (effect.consume ++ tail).take d = (effect.produce ++ tail).take d := by
  rw [NativeKeyedPrefixDemand.compatible_iff]
  constructor
  · intro h name
    obtain ⟨es,edits⟩ := of_descendant path name
    obtain ⟨effect,tail,norm,before,after⟩ := (run_iff es _ _).mp edits.exact
    exact ⟨es,effect,tail,edits,norm,before,by simpa only [before,after] using h name⟩
  · intro h name
    obtain ⟨es,effect,tail,p,norm,before,proof⟩ := h name
    have now : targetCtx name = effect.produce ++ tail := by
      have run' := (run_iff es (ctx name) (effect.produce++tail)).mpr ⟨effect,tail,norm,before,rfl⟩
      exact Option.some.inj (p.exact.symm.trans run')
    simpa only [before,now] using proof

end S8S10.PortOrigin.NativeKeyedStackEffects
