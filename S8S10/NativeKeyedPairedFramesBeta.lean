import S8S10.NativeKeyedPairedFrames

namespace S8S10.PortOrigin.NativeKeyedPairedFrames
open NativeBalancedFanRead (rawRead rawMove)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedOwnerTransport
open NativeKeyedUseSurvival (Core)
open NativeOrdinaryArgumentReady.Regression (source closed r0 r1 f0 fire0 afterOuter operand)

private abbrev cutCtx (b c : Bool) := FanContext.push (key 13 .dupNeg) c (branch b)
private abbrev below (b : Bool) := 10::9::env b

private theorem final_move (b c : Bool) :
    mv (.port 13 0) (cutCtx b c) = (.binder 9,cutCtx b c) := rfl

private theorem after_cut
    (path : Descends mv (below b) (cutCtx b c) (.port 13 0) Γ ctx e) : Γ = below b := by
  cases path with
  | here => rfl
  | lam step _ | fn step _ | arg step _ | follow step _ => rw [final_move] at step; cases step

private theorem after_branch (c : Bool)
    (path : Descends mv (below b) (branch b) (.port 11 (if c then 1 else 0)) Γ ctx e) : Γ = below b := by
  have actual : mv (.port 11 (if c then 1 else 0)) (branch b) = (.follow (.port 13 0),cutCtx b c) :=
    by cases c <;> rfl
  cases path with
  | here => rfl
  | lam step _ | fn step _ | arg step _ => rw [actual] at step; cases step
  | follow step rest =>
    rw [actual] at step
    obtain ⟨h,rfl⟩ := Prod.mk.inj step
    have eq := Readback.View.follow.inj h
    subst_vars
    exact after_cut rest

private theorem inside_scope
    (path : Descends mv (below b) (branch b) (.port 10 2) Γ ctx e) : Γ = below b := by
  have actual : mv (.port 10 2) (branch b) = (.application (.port 11 0) (.port 11 1),branch b) := rfl
  cases path with
  | here => rfl
  | lam step _ | follow step _ => rw [actual] at step; cases step
  | fn step rest =>
    rw [actual] at step
    obtain ⟨h,rfl⟩ := Prod.mk.inj step
    obtain ⟨rfl,rfl⟩ := Readback.View.application.inj h
    exact after_branch false rest
  | arg step rest =>
    rw [actual] at step
    obtain ⟨h,rfl⟩ := Prod.mk.inj step
    obtain ⟨rfl,rfl⟩ := Readback.View.application.inj h
    exact after_branch true rest

/-- The nonempty insertion frame is derived from the actual old body
path, not supplied as an arbitrary artificial environment. -/
theorem cut_scope
    (path : Descends mv (9::env b) (branch b) (.port 9 2) (locals ++ 9::env b) ctx e)
    (cut : NativeKeyedBetaBody.isCut r2.net key 9 (env b) locals ctx e = true) : locals = [10] := by
  have actual : mv (.port 9 2) (branch b) = (.abstraction 10,branch b) := rfl
  generalize scope : locals ++ 9::env b = targetEnv at path
  cases path with
  | here => cases cut
  | fn step _ | arg step _ | follow step _ => rw [actual] at step; cases step
  | lam step rest =>
    rw [actual] at step
    obtain ⟨h,rfl⟩ := Prod.mk.inj step
    obtain rfl := Readback.View.abstraction.inj h
    exact List.append_cancel_right (scope.trans (inside_scope rest))

/-- Paired-frame exclusion reaches every real selected cut. This uses
the old producer barrier and the owner alignment, including internal q. -/
theorem cut_avoid
    (path : Descends mv (9::env b) (branch b) (.port 9 2) (locals ++ 9::env b) ctx e)
    (cut : NativeKeyedBetaBody.isCut r2.net key 9 (env b) locals ctx e = true) :
    ∀ n ∈ NativeKeyedBetaScopeDemand.queried mv (argFuel b) ctx (.port 8 1), n ∉ locals := by
  obtain rfl := cut_scope path cut
  exact avoid_transfer (fun _ _ eq => eq) (of_compatible (compatible b path))
    (fun _ _ => rfl) (paired_avoid b)

/-- Complete old-body Core is derived, not decided or supplied. The only
computed old facts below are the small body read and retained geometry. -/
theorem actual_core (b : Bool) : Core r2.net key 9 8 (env b) (argFuel b) (branch b)
    (22+b.toNat) [] (branch b) (.port 9 2) := by
  apply NativeKeyedBetaDemandGate.core_of_sites wf selected
    (show rawRead r2.net key (22+b.toNat) (9::env b) (branch b) (.port 9 2) =
      some (.lam (.app (.var 1) (.var 1))) by cases b <;> decide +kernel)
  · intro locals other e path reentry
    exact NativeSemanticLexical.compatible_all
      (NativeSemanticLexical.of_syntax (.of_wellFormed wf) body_syntax)
  · intro locals other e path cut
    have comp := compatible b path
    exact ⟨comp,safe_transfer comp (operand_safe b),cut_avoid path cut⟩

/-- Old-root decomposition exposes the two selected occurrences but does
not decide either body Core or any desired post-read. -/
theorem residual : NativeKeyedUseFrontier.Residual r2.net key 9 8 30 [] (fun _ => []) (.pin 0) := by
  change (True ∧ Core r2.net key 9 8 (env false) 23 (branch false)
      22 [] (branch false) (.port 9 2)) ∧
    Core r2.net key 9 8 (env true) 24 (branch true) 23 [] (branch true) (.port 9 2)
  exact ⟨⟨trivial,actual_core false⟩,actual_core true⟩

theorem old_root : rawRead r2.net key 30 [] (fun _ => []) (.pin 0) = some afterOuter := by decide +kernel

theorem nonidentity : ¬ r2.net.HasWire (.port 9 1) (.port 9 2) := by unfold Net.HasWire; decide +kernel

theorem logical_count : NativeKeyedBetaFrontier.count r2.net key 8 30 (fun _ => []) (.pin 0) = 2 := by
  decide +kernel

theorem development : ∃ u fuel, Schedule.Steps Term.Beta 2 afterOuter u ∧
    rawRead r3.net (NativeRetainedFanNames.labelKey r3) fuel [] (fun _ => []) (.pin 0) = some u := by
  have result := NativeKeyedUseFrontier.root_develop wf beta_fire rfl nonidentity old_root residual
  rw [show beta.negativeId = 8 from rfl,logical_count] at result
  exact result

/-- The copied z query lies inside the operand's INTERNAL lambda q, at
its actual root-descendant lexical environment and incoming producer stack. -/
theorem internal_query_path : Descends mv [] (fun _ => []) (.pin 0)
    [14,18,1] (branch false) (.port 16 1) := by
  exact .follow rfl (.lam rfl (.fn rfl (.arg rfl (.lam rfl (.follow rfl
    (.arg rfl (.lam rfl (.arg rfl (.arg rfl .here)))))))))

theorem internal_empty_impossible (fuel : Nat) (Γ : List Nat) :
    rawRead r2.net key fuel Γ (fun _ => []) (.port 16 1) = none :=
  NativeKeyedCopiedOperand.compiled_empty_impossible closed
    (show Schedule.Trace (RefFire NativeAnnLastWitness.oracle) [f0] r0 r1 from .cons fire0 .nil).steps
    copy_fire ⟨rfl,rfl⟩ (by unfold Net.HasWire; decide +kernel) (by decide) fuel Γ

/-- The actual beta PRESTATE is ordinary-unreadable at every fuel, while
old_root supplies its successful keyed observation. -/
theorem ordinary_root_impossible (fuel : Nat) :
    DemandTransparentRead.readAt r2.net fuel [] (.pin 0) = none := by
  cases result : DemandTransparentRead.readAt r2.net fuel [] (.pin 0) with
  | none => rfl
  | some t =>
    obtain ⟨u,tree⟩ := NativeOrdinaryLexicalAncestry.at_descendant result internal_query_path
    obtain ⟨k,read⟩ := tree.keyed key
    have impossible := read (fun _ => [])
    rw [internal_empty_impossible] at impossible
    contradiction

end S8S10.PortOrigin.NativeKeyedPairedFrames
