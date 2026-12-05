import S8S10.NativeKeyedStackEffects
import S8S10.NativeKeyedBetaScopeDemand
import S8S10.NativeKeyedUseFrontier

/-! Selected non-direct beta support need not be tested from empty stacks.
The old body is compared only at attempted reentry through APP.result;
the operand is compared only at actual substitutions. -/
namespace S8S10.PortOrigin.NativeKeyedBetaDemandGate

open NativeBalancedFanRead (rawRead rawMove)
open NativeKeyedBetaBody (isCut Compatible)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedPrefixDemand (demand)
open NativeKeyedStackEffects (PathEdits normalize)
open NativeKeyedUseFrontier (Residual)
open NativeBetaBodySubstitution (headKept)
open NativeKeyedUseSurvival (Core)
open NativeKeyedBetaLeaf (ReadSafe)
open NativeKeyedBetaScopeDemand (queried)

private theorem append_path
    (first : Descends m env ctx e innerEnv innerCtx q)
    (last : Descends m innerEnv innerCtx q finalEnv finalCtx z) :
    Descends m env ctx e finalEnv finalCtx z := by
  induction first with
  | here => exact last
  | lam step _ ih => exact .lam step (ih last)
  | fn step _ ih => exact .fn step (ih last)
  | arg step _ ih => exact .arg step (ih last)
  | follow step _ ih => exact .follow step (ih last)

/-- A selected body's reentry and substitution sites have distinct
semantic requirements. Neither demands universal stack equality, an
empty-stack read, nor a simulated post-state. A retained head before
reentry ensures that a read cannot directly enter the retired lambda
through APP.function. -/
theorem core_of_sites [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (body : rawRead g key rootFuel (i::Γ) rootCtx (.port i 2) = some root)
    (reenter : ∀ {locals ctx e},
      Descends (rawMove g key) (i::Γ) rootCtx (.port i 2) (locals ++ i::Γ) ctx e →
      Readback.mate g e = some (.port j 2) →
      Compatible (rawMove g key) rootFuel rootCtx ctx (.port i 2))
    (atCut : ∀ {locals ctx e},
      Descends (rawMove g key) (i::Γ) rootCtx (.port i 2) (locals ++ i::Γ) ctx e →
      isCut g key i Γ locals ctx e = true →
      Compatible (rawMove g key) argFuel argCtx ctx (.port j 1) ∧
      ReadSafe g key i j argFuel ctx (.port j 1) ∧
      (∀ n ∈ queried (rawMove g key) argFuel ctx (.port j 1), n ∉ locals)) :
    Core g key i j Γ argFuel argCtx rootFuel [] rootCtx (.port i 2) := by
  have go {k locals ctx e v}
      (path : Descends (rawMove g key) (i::Γ) rootCtx (.port i 2) (locals ++ i::Γ) ctx e)
      (outsideFn : e ≠ .port j 0)
      (read : rawRead g key k (locals ++ i::Γ) ctx e = some v) :
      Core g key i j Γ argFuel argCtx k locals ctx e := by
    induction k generalizing locals ctx e v with
    | zero => trivial
    | succ k ih =>
      by_cases cut : isCut g key i Γ locals ctx e = true
      · simp only [Core,if_pos cut]
        obtain ⟨comp,safe,avoid⟩ := atCut path cut
        exact ⟨comp,safe,NativeKeyedBetaScopeDemand.rename_safe avoid⟩
      · have notCut := Bool.eq_false_iff.mpr cut
        have kept : headKept g i j e = true := by
          by_cases lost : headKept g i j e = true
          · exact lost
          · obtain ⟨location,_⟩ := NativeKeyedBodyHeads.reentry wf live read notCut lost
            rcases location with invalid|result
            · exact (outsideFn invalid).elim
            · obtain ⟨_,_,rd,small⟩ := path.read body
              exact NativeKeyedBodyHeads.head_of_compatible wf live body
                (reenter path result) rd small notCut
        simp only [Core,if_neg cut]
        refine ⟨kept,?_⟩
        have kids := NativeKeyedBetaBody.children_away (key := key) (ctx := ctx) kept
        have outside {p : Endpoint} (away : p.away i j) : p ≠ .port j 0 := by
          rintro rfl
          exact away.2 rfl
        obtain ⟨view,next,mv⟩ : ∃ view next, rawMove g key e ctx = (view,next) := ⟨_,_,rfl⟩
        cases view <;> simp only [mv,NativeReadCorridorTransfer.Children] at kids ⊢ <;>
          simp only [rawRead,NativeBalancedFanRead.decode.eq_2,mv] at read
        case neg.abstraction n =>
          obtain ⟨b,child,_⟩ := Option.map_eq_some_iff.mp read
          exact ih (locals := n::locals) (append_path path (.lam mv .here)) (outside kids) child
        case neg.application f a =>
          obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp read
          obtain ⟨arg,right,_⟩ := Option.map_eq_some_iff.mp rest
          exact ⟨ih (append_path path (.fn mv .here)) (outside kids.1) left,
            ih (append_path path (.arg mv .here)) (outside kids.2) right⟩
        case neg.follow q =>
          exact ih (append_path path (.follow mv .here)) (outside kids) read
  exact go (locals := []) .here (by simp) body

/-- Uniform replay from the *actual* normalized word is sufficient:
only the demanded prefix must be unchanged on the compatible tails.
No comparison is needed for a path that does not return to APP.result. -/
theorem body_at_reentry [DecidableEq K] {key : Nat → Tag → K}
    (path : Descends (rawMove g key) (i::Γ) rootCtx (.port i 2) targetEnv ctx e)
    (preserve : ∀ name, ∃ es effect,
      PathEdits g key name rootCtx (.port i 2) ctx e es ∧ normalize es = some effect ∧
      ∀ tail, (effect.consume ++ tail).take (demand g key fuel rootCtx (.port i 2) name) =
        (effect.produce ++ tail).take (demand g key fuel rootCtx (.port i 2) name)) :
    Compatible (rawMove g key) fuel rootCtx ctx (.port i 2) := by
  apply (NativeKeyedStackEffects.compatible_at_descendant_iff path).mpr
  intro name
  obtain ⟨es,effect,edits,nm,stable⟩ := preserve name
  obtain ⟨effect',tail,nm',initial,_⟩ :=
    (NativeKeyedStackEffects.run_iff es _ _).mp edits.exact
  have same : effect = effect' := Option.some.inj (nm.symm.trans nm')
  subst effect'
  exact ⟨es,effect,tail,edits,nm,initial,stable tail⟩

/-- One local, old-side interface for the two semantic path questions.
A cut packet may come from any structure theorem, not necessarily the
copied-binder two-layer case. -/
structure Sites [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat)
    (bodyFuel argFuel : Nat) (Γ : List Nat) (ctx : FanContext.Context K) : Prop where
  reentry : ∀ {locals other e},
    Descends (rawMove g key) (i::Γ) ctx (.port i 2) (locals ++ i::Γ) other e →
    Readback.mate g e = some (.port j 2) →
    Compatible (rawMove g key) bodyFuel ctx other (.port i 2)
  cut : ∀ {locals other e},
    Descends (rawMove g key) (i::Γ) ctx (.port i 2) (locals ++ i::Γ) other e →
    isCut g key i Γ locals other e = true →
    Compatible (rawMove g key) argFuel ctx other (.port j 1) ∧
    ReadSafe g key i j argFuel other (.port j 1) ∧
    (∀ n ∈ queried (rawMove g key) argFuel other (.port j 1), n ∉ locals)

/-- Use paths from the actual old public observation to request precisely
the local obligations at its selected outermost beta occurrences. Each
local shape uses the fuel left at that occurrence by the existing
reader. The found body and old read are derived, not premises on the
path provider. -/
theorem frontier_residual [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (old : rawRead g key fuel Γ ctx e = some t)
    (sites : ∀ {env other q k v},
      Descends (rawMove g key) Γ ctx e env other q →
      Readback.mate g q = some (.port j 2) →
      rawRead g key (k+2) env other q = some v →
      Sites g key i j k (k+1) env other) :
    Residual g key i j fuel Γ ctx e := by
  have go {k env other q v}
      (path : Descends (rawMove g key) Γ ctx e env other q)
      (read : rawRead g key k env other q = some v) :
      Residual g key i j k env other q := by
    induction k generalizing env other q v with
    | zero => trivial
    | succ k ih =>
      by_cases select : Readback.mate g q = some (.port j 2)
      · simp only [Residual,if_pos select]
        cases k with
        | zero =>
          have reg := FanNativeWires.Regular.of_wellFormed wf
          have tag := ReadbackSockets.label_of_mem reg live.2.2.1
          simp [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,select,tag,
            NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify,
            NativeBalancedFanRead.decode.eq_1] at read
        | succ l =>
          have packet := sites (k := l) path select read
          obtain ⟨b,a,body,_,_,_⟩ := NativeKeyedBetaLeaf.beta_decompose wf live
            (PassiveReadNormal.mate_wire select) read
          exact core_of_sites wf live body packet.reentry packet.cut
      · simp only [Residual,if_neg select]
        obtain ⟨view,next,mv⟩ : ∃ view next, rawMove g key q other = (view,next) := ⟨_,_,rfl⟩
        cases view <;> simp only [mv] <;>
          simp only [rawRead,NativeBalancedFanRead.decode.eq_2,mv] at read
        case neg.abstraction n =>
          obtain ⟨b,child,_⟩ := Option.map_eq_some_iff.mp read
          exact ih (append_path path (.lam mv .here)) child
        case neg.application f a =>
          obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp read
          obtain ⟨arg,right,_⟩ := Option.map_eq_some_iff.mp rest
          exact ⟨ih (append_path path (.fn mv .here)) left,ih (append_path path (.arg mv .here)) right⟩
        case neg.follow p =>
          exact ih (append_path path (.follow mv .here)) read
  exact go .here old

end S8S10.PortOrigin.NativeKeyedBetaDemandGate
