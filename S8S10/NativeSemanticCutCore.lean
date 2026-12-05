import S8S10.NativeSemanticLastWrite
import S8S10.NativeKeyedCutHeadExact

namespace S8S10.PortOrigin.NativeSemanticCutCore
open NativeKeyedCopiedOperand (output)
open NativeBalancedFanRead (rawMove rawRead)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedBetaBody (isCut)
open NativeKeyedUseSurvival (Core)
open NativeSemanticLexical (Tree)

private theorem binder_of_cut [DecidableEq K] {key : Nat → Tag → K}
    (cut : isCut g key i Γ locals ctx e = true) : (rawMove g key e ctx).1 = .binder i := by
  unfold isCut at cut
  cases h : (rawMove g key e ctx).1 <;> simp only [h] at cut
  all_goals try contradiction
  rename_i owner
  have found : NativeBalancedFanRead.positions (locals ++ i::Γ) owner = [locals.length] := by
    simpa using cut
  obtain rfl := NativeKeyedBetaBody.cut_owner found
  rfl

/-- Exact selected old proof boundary for this operand/body class.
Intermediate contexts and unqueried keys may change. Equality is tested
only at the top of the actual producer stack at substituted leaves.
No uniqueness assumption about fans elsewhere is needed. -/
theorem core_iff_head [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (live : ActiveAt nativeSignature (output g p n) i j .lam .app)
    (use : g.HasWire e (.port p 1))
    (entry : FanNativeWires.route .lam p n g.nextId e = some (.port j 1))
    (tree : Tree (output g p n) (i::Γ) (.port i 2) t)
    (body : rawRead (output g p n) key bodyFuel (i::Γ) ctx (.port i 2) = some b)
    (operand : rawRead (output g p n) key argFuel Γ ctx (.port j 1) = some a) :
    Core (output g p n) key i j Γ argFuel ctx bodyFuel [] ctx (.port i 2) ↔
      ∀ {locals other q},
        Descends (rawMove (output g p n) key) (i::Γ) ctx (.port i 2) (locals ++ i::Γ) other q →
        isCut (output g p n) key i Γ locals other q = true →
        (ctx (key (g.nextId+2) .dupPos)).head? = (other (key (g.nextId+2) .dupPos)).head? := by
  cases argFuel with
  | zero => contradiction
  | succ k =>
    constructor
    · intro core locals other q path cut
      exact (NativeKeyedTopOperand.compatible_iff_head (fuel := k) wf copy use entry).mp
        (NativeKeyedCutHeadExact.queried_cut_compatible (startLocals := []) path cut body core)
    · intro heads
      have after := contract_wellFormed wf copy
        (nativeRhs_valid _ _ false _ (NativeKeyedCopiedOperand.native_patch false))
      apply NativeKeyedBetaDemandGate.core_of_sites after live body
      · intro _ _ _ _ _
        exact NativeSemanticLexical.compatible_all tree
      · intro locals other q path cut
        have comp := (NativeKeyedTopOperand.compatible_iff_head (fuel := k) wf copy use entry).mpr (heads path cut)
        have old := NativeKeyedBetaBody.compatible_read comp operand
        have binder : (rawMove (output g p n) key q other).1 = .binder i :=
          binder_of_cut cut
        obtain ⟨_,_,_,fresh,absent,_⟩ := NativeSemanticLastWrite.selected_facts tree path binder
          (key (g.nextId+2) .dupPos)
        refine ⟨comp,NativeKeyedCopiedOperandSafe.read_safe wf copy live use entry fresh old,?_⟩
        intro owner asked
        exact absent owner (NativeKeyedSyntaxCut.copied_queries_outer wf copy use entry old asked)

/-- If a semantic (not necessarily direct compiler) body is given, each
actual substituted leaf checks the final write along its whole path.
The path before the final variable corridor may now contain pushes. -/
theorem core_iff_last_write [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (live : ActiveAt nativeSignature (output g p n) i j .lam .app)
    (use : g.HasWire e (.port p 1))
    (entry : FanNativeWires.route .lam p n g.nextId e = some (.port j 1))
    (tree : Tree (output g p n) (i::Γ) (.port i 2) t)
    (body : rawRead (output g p n) key bodyFuel (i::Γ) ctx (.port i 2) = some b)
    (operand : rawRead (output g p n) key argFuel Γ ctx (.port j 1) = some a) :
    Core (output g p n) key i j Γ argFuel ctx bodyFuel [] ctx (.port i 2) ↔
      ∀ {locals other q},
        Descends (rawMove (output g p n) key) (i::Γ) ctx (.port i 2) (locals ++ i::Γ) other q →
        isCut (output g p n) key i Γ locals other q = true →
        ∃ edits, NativeKeyedStackEffects.PathEdits (output g p n) key (key (g.nextId+2) .dupPos)
            ctx (.port i 2) other q edits ∧ (∀ b, NativeKeyedStackEffects.Edit.pop b ∉ edits) ∧
          ∀ b, NativeSemanticLastWrite.lastWrite edits = some b →
            (ctx (key (g.nextId+2) .dupPos)).head? = some b := by
  rw [core_iff_head wf copy live use entry tree body operand]
  let name := key (g.nextId+2) .dupPos
  constructor
  · intro heads locals other q path cut
    obtain ⟨edits, observed, free, _, _, compare⟩ :=
      NativeSemanticLastWrite.selected_facts tree path (binder_of_cut cut) name
    exact ⟨edits, observed, free, compare.mp (heads path cut)⟩
  · intro writes locals other q path cut
    obtain ⟨edits, observed, free, checks⟩ := writes path cut
    have exec := NativeSemanticLastWrite.run_head free observed.exact
    exact (NativeSemanticLastWrite.head_iff _ _ _ exec).mpr checks

end S8S10.PortOrigin.NativeSemanticCutCore
