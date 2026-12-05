import S8S10.NativeKeyedSyntaxCut

/-! A body certificate provider is consulted only at outermost visits
to the consumed APP result. Descents inside one already selected β
are deliberately absent from this interface. -/
namespace S8S10.PortOrigin.NativeKeyedSyntaxFrontier
open NativeBalancedFanRead (rawRead rawMove)
open NativeKeyedUseFrontier (Residual)
open NativeKeyedUseSurvival (Core)
open NativeRetainedFanNames (labelKey)
open Compiler (SyntaxAt)

/-- Actual old read descent up to the first selected APP result along each
path. The terminal cursor itself can be selected. -/
inductive BeforeSelection [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (j : Nat) :
    List Nat → FanContext.Context K → Endpoint →
    List Nat → FanContext.Context K → Endpoint → Prop where
  | here : BeforeSelection g key j env ctx e env ctx e
  | lam (outer : Readback.mate g e ≠ some (.port j 2))
      (step : rawMove g key e ctx = (.abstraction n,next))
      (tail : BeforeSelection g key j (n::env) next (.port n 2) targetEnv targetCtx q) :
      BeforeSelection g key j env ctx e targetEnv targetCtx q
  | fn (outer : Readback.mate g e ≠ some (.port j 2))
      (step : rawMove g key e ctx = (.application f a,next))
      (tail : BeforeSelection g key j env next f targetEnv targetCtx q) :
      BeforeSelection g key j env ctx e targetEnv targetCtx q
  | arg (outer : Readback.mate g e ≠ some (.port j 2))
      (step : rawMove g key e ctx = (.application f a,next))
      (tail : BeforeSelection g key j env next a targetEnv targetCtx q) :
      BeforeSelection g key j env ctx e targetEnv targetCtx q
  | follow (outer : Readback.mate g e ≠ some (.port j 2))
      (step : rawMove g key e ctx = (.follow p,next))
      (tail : BeforeSelection g key j env next p targetEnv targetCtx q) :
      BeforeSelection g key j env ctx e targetEnv targetCtx q

theorem BeforeSelection.append [DecidableEq K] {key : Nat → Tag → K}
    (first : BeforeSelection g key j env ctx e innerEnv innerCtx p)
    (rest : BeforeSelection g key j innerEnv innerCtx p finalEnv finalCtx q) :
    BeforeSelection g key j env ctx e finalEnv finalCtx q := by
  induction first with
  | here => exact rest
  | lam keep step _ ih => exact .lam keep step (ih rest)
  | fn keep step _ ih => exact .fn keep step (ih rest)
  | arg keep step _ ih => exact .arg keep step (ih rest)
  | follow keep step _ ih => exact .follow keep step (ih rest)

/-- An old body provider need not support any occurrences nested under
another selected occurrence. The old root supplies the actual local
body and argument reads with their exact remaining fuel. -/
theorem residual_of_bodies [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (old : rawRead g key fuel Γ ctx e = some t)
    (bodies : ∀ {env other q k b a},
      BeforeSelection g key j Γ ctx e env other q →
      Readback.mate g q = some (.port j 2) →
      rawRead g key k (i::env) other (.port i 2) = some b →
      rawRead g key (k+1) env other (.port j 1) = some a →
      Core g key i j env (k+1) other k [] other (.port i 2)) :
    Residual g key i j fuel Γ ctx e := by
  have go {k env other q v}
      (path : BeforeSelection g key j Γ ctx e env other q)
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
          obtain ⟨b,a,body,arg,_,_⟩ := NativeKeyedBetaLeaf.beta_decompose wf live
            (PassiveReadNormal.mate_wire select) read
          exact bodies path select body arg
      · simp only [Residual,if_neg select]
        obtain ⟨view,next,mv⟩ : ∃ view next, rawMove g key q other = (view,next) := ⟨_,_,rfl⟩
        cases view <;> simp only [mv] <;>
          simp only [rawRead,NativeBalancedFanRead.decode.eq_2,mv] at read
        case neg.abstraction n =>
          obtain ⟨b,child,_⟩ := Option.map_eq_some_iff.mp read
          exact ih (path.append (.lam select mv .here)) child
        case neg.application f a =>
          obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp read
          obtain ⟨arg,right,_⟩ := Option.map_eq_some_iff.mp rest
          exact ⟨ih (path.append (.fn select mv .here)) left,ih (path.append (.arg select mv .here)) right⟩
        case neg.follow p =>
          exact ih (path.append (.follow select mv .here)) read
  exact go .here old

/-- The exact outermost frontier consumes the barrier independently
of the method used to recover it from the earlier history. -/
theorem frontier_of_barrier (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : labelKey r f.negativeId .dupNeg = some name)
    (barrier : NativeKeyedSyntaxStack.AppFronts s.net (labelKey s) (some name))
    (use : r.net.HasWire (.port j 1) (.port f.positiveId 1))
    (away : (Endpoint.port j 1).away f.positiveId f.negativeId)
    (live : ActiveAt nativeSignature s.net i j .lam .app)
    (old : rawRead s.net (labelKey s) fuel [] ctx (.pin 0) = some t)
    (syntaxAt : ∀ {env other q},
      BeforeSelection s.net (labelKey s) j [] ctx (.pin 0) env other q →
      Readback.mate s.net q = some (.port j 2) →
      ∃ w, SyntaxAt s.net (i::env) (.port i 2) w) :
    Residual s.net (labelKey s) i j fuel [] ctx (.pin 0) := by
  have wf := step.wellFormed (reference_compiled_wellFormed closed pre.steps)
  apply residual_of_bodies wf live old
  intro env other q k b a path select body arg
  obtain ⟨w,tree⟩ := syntaxAt path select
  exact NativeKeyedSyntaxCut.core_of_barrier closed pre step rule request
    barrier use away live tree body arg

/-- The provider at actual outermost sites works with any history
establishing the negative input-producer invariant before the copy. -/
theorem frontier_of_inputs (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (inputs : NativeKeyedInputFanHistory.InputFans r)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : labelKey r f.negativeId .dupNeg = some name)
    (app : (appId,.app) ∈ r.net.nodes)
    (outerBody : r.net.HasWire (.port f.positiveId 2) (.port appId 2))
    (use : r.net.HasWire (.port j 1) (.port f.positiveId 1))
    (away : (Endpoint.port j 1).away f.positiveId f.negativeId)
    (live : ActiveAt nativeSignature s.net i j .lam .app)
    (old : rawRead s.net (labelKey s) fuel [] ctx (.pin 0) = some t)
    (syntaxAt : ∀ {env other q},
      BeforeSelection s.net (labelKey s) j [] ctx (.pin 0) env other q →
      Readback.mate s.net q = some (.port j 2) →
      ∃ w, SyntaxAt s.net (i::env) (.port i 2) w) :
    Residual s.net (labelKey s) i j fuel [] ctx (.pin 0) :=
  frontier_of_barrier closed pre step rule request
    (NativeKeyedInputFanHistory.app_fronts_of_inputs closed pre inputs step rule request app outerBody)
    use away live old syntaxAt

/-- In the one-copy class, one actual SyntaxAt certificate for each
selected lexical caller suffices for the entire old root frontier.
Body/argument reads, environment support, and side wire predicates are
derived at each visit, rather than part of the provider. -/
theorem compiled (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (onlyBeta : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : labelKey r f.negativeId .dupNeg = some name)
    (app : (appId,.app) ∈ r.net.nodes)
    (outerBody : r.net.HasWire (.port f.positiveId 2) (.port appId 2))
    (use : r.net.HasWire (.port j 1) (.port f.positiveId 1))
    (away : (Endpoint.port j 1).away f.positiveId f.negativeId)
    (live : ActiveAt nativeSignature s.net i j .lam .app)
    (old : rawRead s.net (labelKey s) fuel [] ctx (.pin 0) = some t)
    (syntaxAt : ∀ {env other q},
      BeforeSelection s.net (labelKey s) j [] ctx (.pin 0) env other q →
      Readback.mate s.net q = some (.port j 2) →
      ∃ w, SyntaxAt s.net (i::env) (.port i 2) w) :
    Residual s.net (labelKey s) i j fuel [] ctx (.pin 0) :=
  frontier_of_inputs closed pre (NativeKeyedInputFanHistory.compiled closed pre onlyBeta)
    step rule request app outerBody use away live old syntaxAt

end S8S10.PortOrigin.NativeKeyedSyntaxFrontier
