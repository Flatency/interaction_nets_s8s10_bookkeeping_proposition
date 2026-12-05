import S8S10.NativeOrdinaryLexicalAncestry
import S8S10.NativeKeyedBetaDemandGate
import S8S10.NativeKeyedBetaNfrcTrace

namespace S8S10.PortOrigin.NativeOrdinaryOpenArgument
open NativeSemanticLexical (Tree)
open NativeBalancedFanRead (rawMove rawRead positions)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedBetaBody (isCut Compatible)
open NativeKeyedBetaLeaf (ReadSafe)
open NativeKeyedBetaScopeDemand (queried)
open NativeKeyedBetaDemandGate (Sites)

/-- Open variable/application trees; transparent physical seams are unrestricted. -/
def lambdaFree : Term → Bool
  | .var _ => true
  | .lam _ => false
  | .app f a => lambdaFree f && lambdaFree a

/-- Every queried owner belongs to the actual successful read's outer scope.
The template's environment need not be that scope. -/
theorem outer_queries [DecidableEq K] {key : Nat → Tag → K}
    (tree : Tree g seed e t) (shape : lambdaFree t = true)
    (hit : rawRead g key fuel Γ ctx e = some a)
    (asked : n ∈ queried (rawMove g key) fuel ctx e) : n ∈ Γ := by
  have layer {E T P} (tr : Tree g E P T) (stack : FanContext.Context K) :
      rawMove g key P stack = (DemandTransparentRead.view g P,(rawMove g key P stack).2) :=
    Prod.ext (NativeKeyedObservedKeys.ordinary_layer (key := key) (ctx := stack) tr.visible).2 rfl
  induction tree generalizing fuel Γ ctx a n with
  | var seen nd lookup =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      have step := layer (.var seen nd lookup) ctx
      rw [rawRead,NativeBalancedFanRead.decode.eq_2,step,seen] at hit
      rw [queried,step,seen] at asked
      dsimp only at hit asked
      simp only [List.mem_singleton] at asked
      subst n
      split at hit <;> try contradiction
      rename_i idx found
      exact List.mem_of_getElem? (NativeKeyedBetaBody.positions_at (by rw [found]; exact .head _))
  | lam seen child ih => contradiction
  | app seen left right ihf iha =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      have step := layer (.app seen left right) ctx
      rw [rawRead,NativeBalancedFanRead.decode.eq_2,step,seen] at hit
      rw [queried,step,seen] at asked
      dsimp only at hit asked
      obtain ⟨f,lh,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨b,rh,_⟩ := Option.map_eq_some_iff.mp rest
      have shapes := Bool.and_eq_true_iff.mp shape
      rcases List.mem_append.mp asked with h|h
      · exact ihf shapes.1 lh h
      · exact iha shapes.2 rh h
  | follow seen tail ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      have step := layer (.follow seen tail) ctx
      rw [rawRead,NativeBalancedFanRead.decode.eq_2,step,seen] at hit
      rw [queried,step,seen] at asked
      dsimp only at hit asked
      exact ih shape hit asked

/-- Actual beta installation safety for any ordinarily readable operand,
including operands containing lambdas. No target read or guessed seam exclusion. -/
theorem operand_safe [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (tree : Tree g seed (.port j 1) t)
    (argument : rawRead g key fuel Γ ctx (.port j 1) = some a) (fresh : i ∉ Γ) :
    ReadSafe g key i j fuel other (.port j 1) := by
  have empty := NativeKeyedBetaBody.compatible_read
    (NativeSemanticLexical.compatible_all (key := key) (right := fun _ => []) tree) argument
  have moved := NativeKeyedBetaBody.compatible_read
    (NativeSemanticLexical.compatible_all (key := key) (right := other) tree) argument
  exact NativeKeyedBetaEmptySupport.argument_safe wf live empty moved fresh

private theorem cut_binder [DecidableEq K] {key : Nat → Tag → K}
    (cut : isCut g key i Γ locals ctx e = true) : (rawMove g key e ctx).1 = .binder i := by
  unfold isCut at cut
  cases h : (rawMove g key e ctx).1 <;> simp only [h] at cut
  all_goals try contradiction
  rename_i owner
  have found : positions (locals ++ i::Γ) owner = [locals.length] := by simpa using cut
  obtain rfl := NativeKeyedBetaBody.cut_owner found
  rfl

/-- Derive all unchanged Sites obligations from the actual lexical body
and an ordinary lambda-free operand. No per-cut lexical/stack premise. -/
theorem sites [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (operandTree : Tree g seed (.port j 1) t) (shape : lambdaFree t = true)
    (bodyTree : Tree g (i::Γ) (.port i 2) b)
    (argument : rawRead g key argFuel Γ ctx (.port j 1) = some a) :
    Sites g key i j bodyFuel argFuel Γ ctx := by
  refine ⟨?_,?_⟩
  · intro locals other e path reentry
    exact NativeSemanticLexical.compatible_all bodyTree
  · intro locals other e path cut
    have binder := cut_binder cut
    have nd := NativeSemanticLexical.binder_nodup bodyTree path binder
    have fresh := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    have comp := NativeSemanticLexical.compatible_all (key := key) (fuel := argFuel)
      (left := ctx) (right := other) operandTree
    refine ⟨comp,operand_safe wf live operandTree argument fresh,?_⟩
    intro n asked
    have member := outer_queries operandTree shape
      (NativeKeyedBetaBody.compatible_read comp argument) asked
    exact (NativeSemanticLexical.cut_outer_absent bodyTree path binder member).2

/-- One operand template covers every shared outermost occurrence. -/
theorem residual [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (operandTree : Tree g seed (.port j 1) a) (shape : lambdaFree a = true)
    (tree : Tree g [] (.pin 0) t)
    (old : rawRead g key fuel [] ctx (.pin 0) = some v) :
    NativeKeyedUseFrontier.Residual g key i j fuel [] ctx (.pin 0) := by
  apply NativeKeyedBetaDemandGate.frontier_residual wf live old
  intro env other q k val path selected hit
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have app : rawMove g key q other = (.application (.port j 0) (.port j 1),other) := by
    simp only [rawMove,selected,ReadbackSockets.label_of_mem reg live.2.2.1]; rfl
  have lam : rawMove g key (.port j 0) other = (.abstraction i,other) := by
    simp only [rawMove,ReadbackSockets.mate_of_wire reg live.2.2.2.2.2.symm,
      ReadbackSockets.label_of_mem reg live.2.1]; rfl
  obtain ⟨u,atApp⟩ := NativeSemanticLexical.descendant tree path
  obtain ⟨b,atBody⟩ := NativeSemanticLexical.descendant atApp (.fn app (.lam lam .here))
  obtain ⟨_,_,_,arg,_,_⟩ := NativeKeyedBetaLeaf.beta_decompose wf live
    (PassiveReadNormal.mate_wire selected) hit
  exact sites wf live operandTree shape atBody arg

/-- Actual closed mixed history supplies the lexical ancestors. The only
local observation supplied is OLD, at an actual root descendant. -/
theorem compiled_ready (closed : source.Closed)
    (run : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (allowed : ∀ a ∈ fs, NativeKeyedHistorySupport.Allowed a)
    (live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .app)
    (path : Descends (rawMove r.net (NativeRetainedFanNames.labelKey r))
      [] rootCtx (.pin 0) seed seedCtx (.port f.negativeId 1))
    (operand : DemandTransparentRead.readAt r.net k seed (.port f.negativeId 1) = some a)
    (shape : lambdaFree a = true) : NativeKeyedBetaNfrcTrace.BodyReady r f ctx := by
  obtain ⟨_,_,_,tree⟩ := NativeOrdinaryLexicalAncestry.compiled closed run allowed
  obtain ⟨u,localTree⟩ := NativeSemanticLexical.descendant tree path
  have eq := DemandTransparentRead.ReadsAt.unique localTree.read ⟨k,operand⟩
  subst u
  intro fuel t hit
  exact residual (reference_compiled_wellFormed closed run.steps) live localTree shape tree hit

end S8S10.PortOrigin.NativeOrdinaryOpenArgument
