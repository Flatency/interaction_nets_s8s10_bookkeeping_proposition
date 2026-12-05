import S8S10.NativeKeyedCutPrefix
import S8S10.NativeKeyedScopedPublicBeta
import S8S10.NativeKeyedCopiedOperandSafeRegression

namespace S8S10.PortOrigin.NativeKeyedBetaDemandGate.Regression

open NativeKeyedCopiedOperand.Regression
open NativeBalancedFanRead (rawMove rawRead)
open NativeRetainedFanNames (labelKey)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedUseSurvival (Core)
open NativeKeyedUseFrontier (Residual)

private abbrev key := labelKey r2
private abbrev mv := rawMove r2.net key
private abbrev env (b : Bool) := [12+b.toNat,1]
private abbrev cut (b c : Bool) := FanContext.push (key 11 .dupNeg) c (branch b)

private theorem body_move (b : Bool) :
    mv (.port 9 2) (branch b) = (.application (.port 10 0) (.port 10 1),branch b) := by rfl

private theorem left_move (b : Bool) :
    mv (.port 10 0) (branch b) = (.follow (.port 11 0),cut b false) := by rfl

private theorem right_move (b : Bool) :
    mv (.port 10 1) (branch b) = (.follow (.port 11 0),cut b true) := by rfl

private theorem final_move (b c : Bool) :
    mv (.port 11 0) (cut b c) = (.binder 9,cut b c) := by rfl

private theorem after_cut
    (p : Descends mv (9::env b) (cut b c) (.port 11 0) Γ ctx e) :
    Γ = 9::env b ∧ ctx = cut b c ∧ e = .port 11 0 := by
  cases p with
  | here => exact ⟨rfl,rfl,rfl⟩
  | lam step _ => rw [final_move] at step; cases step
  | fn step _ => rw [final_move] at step; cases step
  | arg step _ => rw [final_move] at step; cases step
  | follow step _ => rw [final_move] at step; cases step

private theorem after_branch (c : Bool)
    (p : Descends mv (9::env b) (branch b) (.port 10 (if c then 1 else 0)) Γ ctx e) :
    (Γ = 9::env b ∧ ctx = branch b ∧ e = .port 10 (if c then 1 else 0)) ∨
    (Γ = 9::env b ∧ ctx = cut b c ∧ e = .port 11 0) := by
  have actual : mv (.port 10 (if c then 1 else 0)) (branch b) = (.follow (.port 11 0), cut b c) :=
    by cases c <;> rfl
  cases p with
  | here => exact .inl ⟨rfl,rfl,rfl⟩
  | lam step _ => rw [actual] at step; cases step
  | fn step _ => rw [actual] at step; cases step
  | arg step _ => rw [actual] at step; cases step
  | follow step rest =>
    rw [actual] at step
    obtain ⟨h,rfl⟩ := Prod.mk.inj step
    have := Readback.View.follow.inj h
    subst_vars
    exact .inr (after_cut rest)

private theorem body_paths
    (p : Descends mv (9::env b) (branch b) (.port 9 2) Γ ctx e) :
    Γ = 9::env b ∧
      ((ctx = branch b ∧ (e = .port 9 2 ∨ e = .port 10 0 ∨ e = .port 10 1)) ∨
       ∃ c, ctx = cut b c ∧ e = .port 11 0) := by
  cases p with
  | here => exact ⟨rfl,.inl ⟨rfl,.inl rfl⟩⟩
  | lam step _ => rw [body_move] at step; cases step
  | follow step _ => rw [body_move] at step; cases step
  | fn step rest =>
    rw [body_move] at step
    obtain ⟨h,rfl⟩ := Prod.mk.inj step
    obtain ⟨rfl,rfl⟩ := Readback.View.application.inj h
    rcases after_branch false rest with ⟨g,s,out⟩|⟨g,s,out⟩
    · exact ⟨g,.inl ⟨s,.inr (.inl out)⟩⟩
    · exact ⟨g,.inr ⟨false,s,out⟩⟩
  | arg step rest =>
    rw [body_move] at step
    obtain ⟨h,rfl⟩ := Prod.mk.inj step
    obtain ⟨rfl,rfl⟩ := Readback.View.application.inj h
    rcases after_branch true rest with ⟨g,s,out⟩|⟨g,s,out⟩
    · exact ⟨g,.inl ⟨s,.inr (.inr out)⟩⟩
    · exact ⟨g,.inr ⟨true,s,out⟩⟩

private theorem old_body (b : Bool) :
    rawRead r2.net key 3 (9::env b) (branch b) (.port 9 2) =
      some (.app (.var 0) (.var 0)) := by cases b <;> decide +kernel

/-- For both genuine contexts this proves the entire selected body
certificate at any sufficient fuel using exact old paths and actual
wired operand safety at the original entry; the footprint theorem
transfers that safety to each actual substitution site. -/
theorem actual_core (b : Bool) (sufficient : 3 ≤ bodyFuel) (argEnough : 2 ≤ argFuel) :
    Core r2.net key 9 8 (env b) argFuel (branch b) bodyFuel [] (branch b) (.port 9 2) := by
  have copy : ActiveAt nativeSignature r1.net 7 6 .lam .dupNeg := by
    unfold ActiveAt Net.HasWire
    decide +kernel
  have use : r1.net.HasWire (.port 8 1) (.port 7 1) := by unfold Net.HasWire; decide +kernel
  have old := NativeReadCorridorTransfer.mono (operand_at_actual_stack b) argEnough
  have fresh : 9 ∉ env b := by cases b <;> decide
  have safe := NativeKeyedCopiedOperandSafe.read_safe (key := key) wf1 copy selected_live use rfl fresh old
  have checks : NativeKeyedCutPrefix.Requirements r2.net key 9 8 bodyFuel argFuel (env b) (branch b) := by
    refine ⟨safe,?_,?_⟩
    · intro locals ctx e path hit
      rcases (body_paths path).2 with ⟨_, rfl|rfl|rfl⟩|⟨c,_,rfl⟩ <;> cases hit
    · intro locals ctx e path isCut
      obtain ⟨scope,location⟩ := body_paths path
      have plain : locals = [] := by
        have eq := congrArg List.length scope
        simp only [List.length_append] at eq
        exact List.length_eq_zero_iff.mp (by omega)
      subst locals
      rcases location with ⟨rfl,rfl|rfl|rfl⟩|⟨c,rfl,rfl⟩
      · cases isCut
      · cases isCut
      · cases isCut
      · exact ⟨(NativeKeyedCutPrefix.compatible_iff path).mp (cut_compatible b c argFuel),by simp⟩
  exact core_of_sites wf2 selected_live (NativeReadCorridorTransfer.mono (old_body b) sufficient)
    checks.sites.reentry checks.sites.cut

/-- At the full old root, only two selected body certificates occur.
The computation exposes their locations without deciding either Core. -/
theorem actual_residual : Residual r2.net key 9 8 30 [] (fun _ => []) (.pin 0) := by
  change (True ∧ Core r2.net key 9 8 (env false) 23 (branch false)
             22 [] (branch false) (.port 9 2)) ∧
    Core r2.net key 9 8 (env true) 24 (branch true) 23 [] (branch true) (.port 9 2)
  exact ⟨⟨trivial,actual_core false (by decide) (by decide)⟩,
    actual_core true (by decide) (by decide)⟩

theorem actual_development : ∃ u fuel, Schedule.Steps Term.Beta 2 afterOuter u ∧
    rawRead r3.net (labelKey r3) fuel [] (fun _ => []) (.pin 0) = some u := by
  have result := NativeKeyedUseFrontier.root_develop wf2 fire2 rfl nonidentity old_root actual_residual
  rw [show f2.negativeId = 8 from rfl,logical_count] at result
  exact result

/-- Read each actual substituted argument directly at its old arriving
stack. Neither compatibility with the original itinerary nor any
post-beta reading is used to build these scoped sites. -/
theorem actual_scoped_sites (b : Bool)
    (_body : rawRead r2.net key bodyFuel (9::env b) (branch b) (.port 9 2) = some bodyTerm)
    (operand : rawRead r2.net key argFuel (env b) (branch b) (.port 8 1) = some operandTerm) :
    NativeKeyedScopedBeta.Sites r2.net key 9 8 (env b) (branch b) bodyTerm operandTerm := by
  constructor
  · intro locals ctx e path hit
    rcases (body_paths path).2 with ⟨_, rfl|rfl|rfl⟩|⟨c,_,rfl⟩ <;> cases hit
  · intro locals ctx e path isCut
    obtain ⟨scope,location⟩ := body_paths path
    have plain : locals = [] := by
      have eq := congrArg List.length scope
      simp only [List.length_append] at eq
      exact List.length_eq_zero_iff.mp (by omega)
    subst locals
    rcases location with ⟨rfl,rfl|rfl|rfl⟩|⟨c,rfl,rfl⟩
    · cases isCut
    · cases isCut
    · cases isCut
    · have oldValue := NativeKeyedOrdinaryRead.decode_unique operand (operand_at_actual_stack b)
      subst operandTerm
      have cutRead : rawRead r2.net key 2 (env b) (cut b c) (.port 8 1) =
          some (.var 0) := by cases b <;> cases c <;> decide +kernel
      have copy : ActiveAt nativeSignature r1.net 7 6 .lam .dupNeg := by
        unfold ActiveAt Net.HasWire
        decide +kernel
      have use : r1.net.HasWire (.port 8 1) (.port 7 1) := by unfold Net.HasWire; decide +kernel
      have fresh : 9 ∉ env b := by cases b <;> decide
      exact ⟨2,NativeKeyedCopiedOperandSafe.read_safe (key := key) wf1 copy selected_live use rfl fresh cutRead,
        cutRead⟩

private theorem actual_scoped_frontier :
    NativeKeyedBetaFrontier.FrontierBy r2.net key 9 8
      (NativeKeyedScopedBeta.AtApp r2 9 8) 30 [] (fun _ => []) (.pin 0) := by
  have actual (b : Bool) (k : Nat) (q : Endpoint) :
      NativeKeyedScopedBeta.AtApp r2 9 8 (k+1) (env b) (branch b) q :=
    ⟨by cases b <;> decide,fun _ _ => actual_scoped_sites b⟩
  -- Expose the two old occurrences and use the explicit local certificates.
  repeat' first
    | exact actual false 22 (.port 15 0)
    | exact actual true 23 (.port 15 0)
    | (change _ ∧ _; constructor)
    | rfl
    | exact True.intro
    | decide +kernel

theorem actual_scoped_development : ∃ u fuel, Schedule.Steps Term.Beta 2 afterOuter u ∧
    rawRead r3.net (labelKey r3) fuel [] (fun _ => []) (.pin 0) = some u := by
  have result := NativeKeyedScopedBeta.root_from_frontier wf2 fire2 rfl nonidentity old_root actual_scoped_frontier
  rw [show f2.negativeId = 8 from rfl,logical_count] at result
  exact result

private theorem nonfan (fire : RefFire o r f s) (off : f.action.pairing = none) :
    SourceTableSemantics.Fires R source r f s :=
  SourceTableSemantics.of_justified fire (by intro _ hit; rw [off] at hit; cases hit)

/-- The compiled two-occurrence beta extends the original public
certificate via direct reads at its four actual old substitution sites. -/
theorem actual_public_certificate (R : SourceTableSemantics.Reader) :
    NativeKeyedRootCertificate.Cert source r3 := by
  have pre : Schedule.Trace (SourceTableSemantics.Fires R source) [f0,f1] r0 r2 :=
    .cons (nonfan fire0 rfl) (.cons (nonfan fire1 rfl) .nil)
  have cert : NativeKeyedRootCertificate.Cert source r2 :=
    ⟨1,afterOuter,.cons source_beta .nil,⟨30,old_root⟩⟩
  exact NativeKeyedScopedPublicBeta.certificate closed pre (nonfan fire2 rfl) rfl nonidentity
    cert old_root actual_scoped_frontier

end S8S10.PortOrigin.NativeKeyedBetaDemandGate.Regression
