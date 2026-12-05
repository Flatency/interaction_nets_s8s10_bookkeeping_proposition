import S8S10.NativeKeyedBodyHeads
import S8S10.NativeReadableBetaAdapter
import S8S10.DemandSkeletonTransport

/-! Real compiled histories with beta and syntax-preserving administrative
steps supply local ordinary reading along every keyed descendant cursor.
No local read or target term is supplied as a support certificate. -/
namespace S8S10.PortOrigin.NativeKeyedHistorySupport
open NativeBalancedFanRead (rawRead rawMove)
open NativeKeyedBodyHeads (Descends)
open DemandTransparentRead (readAt)
open Schedule (Trace Steps)

/-- A structural action class; no semantic readback test. Beta includes
both direct identity and arbitrary non-direct bodies. -/
def Allowed (f : Frame) : Prop :=
  f.action = ⟨.lam,.app,none⟩ ∨
  AffineAdminPatch.shapePreserving f.action.positive f.action.negative = true

/-- Arbitrary finite interleavings, starting even after earlier copying.
The starting root must be readable; intermediate reads are derived. -/
theorem trace (wf : r.net.WellFormed nativeSignature [.neg])
    (run : Trace (RefFire o) fs r s) (allowed : ∀ f ∈ fs, Allowed f)
    (old : DemandTransparentRead.ReadsRoot r.net t) :
    ∃ count w, Steps Term.Beta count t w ∧ DemandTransparentRead.ReadsRoot s.net w := by
  induction run generalizing t with
  | nil => exact ⟨0,t,.nil,old⟩
  | @cons r f u fs s one tail ih =>
    have rest := fun a (mem : a ∈ fs) => allowed a (.tail _ mem)
    rcases allowed f (.head _) with beta | shape
    · obtain ⟨n,v,steps,next⟩ := NativeReadableBetaAdapter.complete wf one beta old
      obtain ⟨m,w,more,last⟩ := ih (one.wellFormed wf) rest next
      exact ⟨n+m,w,NativeResidualBeta.append_steps steps more,last⟩
    · have next := (DemandSkeletonTransport.read_iff (.cons one .nil) wf
        (fun a mem => List.mem_singleton.mp mem ▸ shape)).mp old
      exact ih (one.wellFormed wf) rest next

/-- Real compiler initialization removes the initial-read premise. -/
theorem compiled (closed : t.Closed)
    (run : Trace (RefFire o) fs (refInit A t) s) (allowed : ∀ f ∈ fs, Allowed f) :
    ∃ count w, Steps Term.Beta count t w ∧ DemandTransparentRead.ReadsRoot s.net w :=
  trace (compileRoot_wellFormed A t closed) run allowed
    ⟨_,DemandTransparentRead.compile_at_bound A closed⟩

private theorem ordinary_move [DecidableEq K] {key : Nat → Tag → K}
    (hit : readAt g fuel env e = some t) (step : rawMove g key e ctx = (v,next)) :
    DemandTransparentRead.view g e = v := by
  have visible : DemandTransparentRead.view g e ≠ .stuck := by
    intro no
    cases fuel <;> simp only [readAt,no] at hit <;> contradiction
  have same := (NativeKeyedObservedKeys.ordinary_layer (key := key) (ctx := ctx) visible).2
  simpa only [step] using same.symm

/-- Navigate the actual keyed cursor, including stack changes, through a
successful ordinary tree. Each descendant gets its own ordinary local read.
No keyed term equality, fresh physical owner or final read is assumed. -/
theorem descendant_ordinary [DecidableEq K] {key : Nat → Tag → K}
    (path : Descends (rawMove g key) env ctx e targetEnv targetCtx q)
    (hit : readAt g fuel env e = some t) :
    ∃ k u, readAt g k targetEnv q = some u ∧ u.treeSize ≤ t.treeSize := by
  induction path generalizing fuel t with
  | here => exact ⟨fuel,t,hit,Nat.le_refl _⟩
  | lam step tail ih =>
    have layer := ordinary_move hit step
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [readAt,layer] at hit
      obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨l,u,read,small⟩ := ih body
      exact ⟨l,u,read,by simp only [Term.treeSize]; omega⟩
  | fn step tail ih =>
    have layer := ordinary_move hit step
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [readAt,layer] at hit
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,_,rfl⟩ := Option.map_eq_some_iff.mp rest
      obtain ⟨l,u,read,small⟩ := ih left
      exact ⟨l,u,read,by simp only [Term.treeSize]; omega⟩
  | arg step tail ih =>
    have layer := ordinary_move hit step
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [readAt,layer] at hit
      obtain ⟨fn,_,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      obtain ⟨l,u,read,small⟩ := ih right
      exact ⟨l,u,read,by simp only [Term.treeSize]; omega⟩
  | follow step tail ih =>
    have layer := ordinary_move hit step
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [readAt,layer] at hit
      exact ih hit

/-- For every local keyed cursor in an allowed compiled history, local
ordinary reading and an empty positive-fan footprint follow from history.
The witness can be increased beyond any requested reader fuel. -/
theorem compiled_local [DecidableEq K] (key : Nat → Tag → K)
    (closed : t.Closed) (run : Trace (RefFire o) fs (refInit A t) s)
    (allowed : ∀ f ∈ fs, Allowed f)
    (path : Descends (rawMove s.net key) [] rootCtx (.pin 0) env ctx e)
    (minimum : Nat) :
    ∃ fuel v, minimum ≤ fuel ∧ readAt s.net fuel env e = some v ∧
      (∀ stack, NativeKeyedObservedKeys.observed s.net key fuel stack e = []) ∧
      ∀ left right, NativeKeyedBetaBody.Compatible (rawMove s.net key) fuel left right e := by
  obtain ⟨_,_,_,rootFuel,root⟩ := compiled closed run allowed
  obtain ⟨k,v,localRead,_⟩ := descendant_ordinary path root
  have hit := DemandTransparentRead.readAt_mono localRead (Nat.le_max_left k minimum)
  exact ⟨max k minimum,v,Nat.le_max_right _ _,hit,
    fun _ => NativeKeyedObservedKeys.ordinary_unobserved hit,
    fun _ _ => NativeKeyedObservedKeys.compatible_of_ordinary hit⟩

/-- An empty larger dynamic footprint has an empty finite prefix. -/
theorem observed_prefix [DecidableEq K] {key : Nat → Tag → K}
    (bound : small ≤ large)
    (empty : NativeKeyedObservedKeys.observed g key large ctx e = []) :
    NativeKeyedObservedKeys.observed g key small ctx e = [] := by
  induction small generalizing large ctx e with
  | zero => rfl
  | succ small ih =>
    cases large with
    | zero => omega
    | succ large =>
      have le : small ≤ large := by omega
      obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      rw [NativeKeyedObservedKeys.observed,step] at empty ⊢
      obtain ⟨head,tail⟩ := List.append_eq_nil_iff.mp empty
      rw [head]
      simp only [List.nil_append]
      cases v with
      | stuck | binder => rfl
      | abstraction => exact ih le tail
      | follow => exact ih le tail
      | application =>
        obtain ⟨left,right⟩ := List.append_eq_nil_iff.mp tail
        simp only [ih le left,ih le right,List.nil_append]

/-- The history forbids all positive-principal observations on a visible
local tree, for every requested fuel and every incoming stack. -/
theorem compiled_unobserved [DecidableEq K] (key : Nat → Tag → K)
    (closed : t.Closed) (run : Trace (RefFire o) fs (refInit A t) s)
    (allowed : ∀ f ∈ fs, Allowed f)
    (path : Descends (rawMove s.net key) [] rootCtx (.pin 0) env ctx e)
    (fuel : Nat) (stack : FanContext.Context K) :
    NativeKeyedObservedKeys.observed s.net key fuel stack e = [] := by
  obtain ⟨_,_,bound,_,empty,_⟩ := compiled_local key closed run allowed path fuel
  exact observed_prefix bound (empty stack)

/-- Arbitrary cross-stack compatibility now comes from the actual history
and root-to-local cursor, without a local footprint or read premise. -/
theorem compiled_compatible [DecidableEq K] (key : Nat → Tag → K)
    (closed : t.Closed) (run : Trace (RefFire o) fs (refInit A t) s)
    (allowed : ∀ f ∈ fs, Allowed f)
    (path : Descends (rawMove s.net key) [] rootCtx (.pin 0) env ctx e) :
    NativeKeyedBetaBody.Compatible (rawMove s.net key) fuel left right e :=
  NativeKeyedObservedKeys.compatible_empty (compiled_unobserved key closed run allowed path fuel left)

/-- Selected-body head guards are inferred for every successful descendant
of a visible body. Only actual old paths/reads and the non-cut test remain;
the formerly supplied local-ordinary-body premise is absent. -/
theorem compiled_body_heads [DecidableEq K] (key : Nat → Tag → K)
    (closed : t.Closed) (run : Trace (RefFire o) fs (refInit A t) s)
    (allowed : ∀ f ∈ fs, Allowed f)
    (live : ActiveAt nativeSignature s.net i j .lam .app)
    (bodyPath : Descends (rawMove s.net key) [] rootCtx (.pin 0) (i :: Γ) bodyCtx (.port i 2))
    (bodyRead : rawRead s.net key bodyFuel (i :: Γ) bodyCtx (.port i 2) = some b)
    (path : Descends (rawMove s.net key) (i :: Γ) bodyCtx (.port i 2) (locals ++ i :: Γ) ctx e)
    (notCut : NativeKeyedBetaBody.isCut s.net key i Γ locals ctx e = false) :
    NativeBetaBodySubstitution.headKept s.net i j e = true := by
  obtain ⟨_,_,_,ordinary,_,_⟩ := compiled_local key closed run allowed bodyPath 0
  exact NativeKeyedBodyHeads.descendant_head_of_ordinary
    (reference_compiled_wellFormed closed run.steps) live ordinary bodyRead path notCut

end S8S10.PortOrigin.NativeKeyedHistorySupport
