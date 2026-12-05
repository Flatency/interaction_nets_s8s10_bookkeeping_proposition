import S8S10.NativeKeyedSyntaxCut

/-! For the installed two-layer copied-binder operand and a syntax-certified
body, the only context comparison needed by the old beta Core is its
inspected top bit at actual substitution sites. -/
namespace S8S10.PortOrigin.NativeKeyedCutHeadExact
open NativeKeyedCopiedOperand (output)
open NativeBalancedFanRead (rawMove rawRead)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedBetaBody (isCut Compatible)
open NativeKeyedBetaScopeDemand (queried)
open NativeKeyedUseSurvival (Core)
open Compiler (SyntaxAt)

private theorem queried_cut_compatible [DecidableEq K] {key : Nat → Tag → K} {startLocals : List Nat}
    (path : Descends (rawMove g key) (startLocals ++ i::Γ) ctx e (locals ++ i::Γ) other q)
    (cut : isCut g key i Γ locals other q = true)
    (read : rawRead g key fuel (startLocals ++ i::Γ) ctx e = some t)
    (core : Core g key i j Γ argFuel argCtx fuel startLocals ctx e) :
    Compatible (rawMove g key) argFuel argCtx other (.port j 1) := by
  have go {E C P EE CC PP} (path : Descends (rawMove g key) E C P EE CC PP) :
      ∀ {A B k val}, E = A ++ i::Γ → EE = B ++ i::Γ →
      isCut g key i Γ B CC PP = true →
      rawRead g key k E C P = some val →
      Core g key i j Γ argFuel argCtx k A C P →
      Compatible (rawMove g key) argFuel argCtx CC (.port j 1) := by
    induction path with
    | here =>
      intro A B k val lex1 lex2 cut read core
      have eq : A = B := List.append_cancel_right (lex1.symm.trans lex2)
      subst A
      cases k with
      | zero => contradiction
      | succ n =>
        simp only [Core,if_pos cut] at core
        exact core.1
    | lam step tail ih =>
      intro A B k val lex1 lex2 cut read core
      cases k with
      | zero => contradiction
      | succ n =>
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at read
        obtain ⟨body,hit,_⟩ := Option.map_eq_some_iff.mp read
        simp only [Core,isCut,step,Bool.false_eq_true,if_false] at core
        exact ih (A := _ :: A) (by simp [lex1]) lex2 cut hit core.2
    | fn step tail ih =>
      intro A B k val lex1 lex2 cut read core
      cases k with
      | zero => contradiction
      | succ n =>
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at read
        obtain ⟨fn,hit,_⟩ := Option.bind_eq_some_iff.mp read
        simp only [Core,isCut,step,Bool.false_eq_true,if_false] at core
        exact ih lex1 lex2 cut hit core.2.1
    | arg step tail ih =>
      intro A B k val lex1 lex2 cut read core
      cases k with
      | zero => contradiction
      | succ n =>
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at read
        obtain ⟨fn,_,rest⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨arg,hit,_⟩ := Option.map_eq_some_iff.mp rest
        simp only [Core,isCut,step,Bool.false_eq_true,if_false] at core
        exact ih lex1 lex2 cut hit core.2.2
    | follow step tail ih =>
      intro A B k val lex1 lex2 cut read core
      cases k with
      | zero => contradiction
      | succ n =>
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at read
        simp only [Core,isCut,step,Bool.false_eq_true,if_false] at core
        exact ih lex1 lex2 cut read core.2
  exact go path rfl rfl cut read core

/-- Exact selected old proof boundary for this operand/body class.
Intermediate contexts and unqueried keys may change. Equality is tested
only at the top of the actual producer stack at substituted leaves.
No uniqueness assumption about fans elsewhere is needed. -/
theorem core_iff_cut_heads [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (live : ActiveAt nativeSignature (output g p n) i j .lam .app)
    (use : g.HasWire e (.port p 1))
    (entry : FanNativeWires.route .lam p n g.nextId e = some (.port j 1))
    (tree : SyntaxAt (output g p n) (i::Γ) (.port i 2) t)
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
        (queried_cut_compatible (startLocals := []) path cut body core)
    · intro heads
      have after := contract_wellFormed wf copy
        (nativeRhs_valid _ _ false _ (NativeKeyedCopiedOperand.native_patch false))
      apply NativeKeyedBetaDemandGate.core_of_sites after live body
      · intro _ _ _ _ _
        exact NativeKeyedSyntaxCut.syntax_compatible_all after tree
      · intro locals other q path cut
        have comp := (NativeKeyedTopOperand.compatible_iff_head (fuel := k) wf copy use entry).mpr (heads path cut)
        have old := NativeKeyedBetaBody.compatible_read comp operand
        have nd := NativeKeyedSyntaxCut.cut_nodup (.of_wellFormed after) tree path cut
        have fresh : i ∉ Γ := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
        refine ⟨comp,NativeKeyedCopiedOperandSafe.read_safe wf copy live use entry fresh old,?_⟩
        intro owner asked
        exact NativeKeyedSyntaxCut.absent_in_locals nd
          (NativeKeyedSyntaxCut.copied_queries_outer wf copy use entry old asked)

end S8S10.PortOrigin.NativeKeyedCutHeadExact
