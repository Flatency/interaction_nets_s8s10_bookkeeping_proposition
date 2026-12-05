import S8S10.NativeOrdinaryCutDemand

namespace S8S10.PortOrigin.NativeOrdinaryArgumentReady
open NativeSemanticLexical (Tree)
open NativeBalancedFanRead (rawMove rawRead positions)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedBetaBody (isCut)
open NativeKeyedBetaDemandGate (Sites)

private theorem cut_binder [DecidableEq K] {key : Nat → Tag → K}
    (cut : isCut g key i Γ locals ctx e = true) : (rawMove g key e ctx).1 = .binder i := by
  unfold isCut at cut
  cases h : (rawMove g key e ctx).1 <;> simp only [h] at cut
  all_goals try contradiction
  rename_i owner
  have found : positions (locals ++ i::Γ) owner = [locals.length] := by simpa using cut
  obtain rfl := NativeKeyedBetaBody.cut_owner found
  rfl

/-- Infer unchanged Sites for arbitrary ordinary semantic bodies and
operands, including internal lambdas. No per-cut lexical/stack premise. -/
theorem sites [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (operandTree : Tree g seed (.port j 1) t)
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
    refine ⟨comp,NativeOrdinaryOpenArgument.operand_safe wf live operandTree argument fresh,?_⟩
    intro n asked
    exact NativeOrdinaryCutDemand.queries_avoid
      (NativeOrdinaryOpenArgument.operand_safe wf live operandTree argument fresh)
      (NativeKeyedBetaBody.compatible_read comp argument) fresh
      (fun owner mem => (NativeSemanticLexical.cut_outer_absent bodyTree path binder mem).2)
      (NativeOrdinaryCutDemand.cut_demands bodyTree path binder) n asked

/-- Each selected old occurrence supplies both its operand and body Trees.
No independent operand observation/path or syntax restriction remains. -/
theorem residual [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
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
  obtain ⟨a,atArg⟩ := NativeSemanticLexical.descendant atApp (.arg app .here)
  exact sites wf live atArg atBody arg

/-- Any old successful ordinary root automatically supplies all existing
keyed frontier obligations, at every fuel and incoming stack. -/
theorem of_root [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (ordinary : DemandTransparentRead.readAt g k [] (.pin 0) = some v)
    (old : rawRead g key fuel [] ctx (.pin 0) = some t) :
    NativeKeyedUseFrontier.Residual g key i j fuel [] ctx (.pin 0) :=
  residual wf live (NativeOrdinaryLexicalAncestry.of_root ordinary) old

/-- Closed compilation and the real allowed mixed prefix discharge
BodyReady outright. No local read, path, Core, or target read is assumed. -/
theorem compiled_ready (closed : source.Closed)
    (run : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (allowed : ∀ a ∈ fs, NativeKeyedHistorySupport.Allowed a)
    (live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .app) :
    NativeKeyedBetaNfrcTrace.BodyReady r f ctx := by
  obtain ⟨_,_,_,tree⟩ := NativeOrdinaryLexicalAncestry.compiled closed run allowed
  intro fuel t hit
  exact residual (reference_compiled_wellFormed closed run.steps) live tree hit

/-- Actual beta development from any ordinary-readable prestate. The
logical count is the existing old keyed frontier count, including zero
and multiple occurrences. No post-read or Residual is supplied. -/
theorem firing_development (wf : r.net.WellFormed nativeSignature [.neg])
    (fire : RefFire o r f s) (beta : f.action = ⟨.lam,.app,none⟩)
    (nonidentity : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (ordinary : DemandTransparentRead.readAt r.net k [] (.pin 0) = some v)
    (old : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t) :
    ∃ u outFuel, Schedule.Steps Term.Beta
      (NativeKeyedBetaFrontier.count r.net (NativeRetainedFanNames.labelKey r)
        f.negativeId fuel ctx (.pin 0)) t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel [] ctx (.pin 0) = some u := by
  have live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .app := by
    cases fire with
    | @fire i j p n rhs live rule =>
      obtain rfl := congrArg Action.positive beta
      obtain rfl := congrArg Action.negative beta
      exact live
  exact NativeKeyedUseFrontier.root_develop wf fire beta nonidentity old
    (of_root wf live ordinary old)

end S8S10.PortOrigin.NativeOrdinaryArgumentReady
