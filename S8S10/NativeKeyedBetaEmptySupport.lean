import S8S10.NativeKeyedPrefixDemand
import S8S10.NativeKeyedBodyHeads

namespace S8S10.PortOrigin.NativeKeyedBetaEmptySupport

open NativeBalancedFanRead (rawRead rawMove positions)
open NativeKeyedBetaLeaf (ReadSafe)
open NativeKeyedBetaBody (isCut)
open NativeKeyedBodyHeads (Descends)
open NativeBetaBodySubstitution (headKept)
open NativeReadCorridorTransfer (Children)
open FanNativeWires (Regular)

/-- The already-proved retained head criterion now consumes an empty-stack
keyed read instead of an ordinary reader or whole-stack equality. -/
theorem descendant_head [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (empty : rawRead g key rootFuel envEmpty (fun _ => []) (.port i 2) = some z)
    (body : rawRead g key rootFuel (i::Γ) rootCtx (.port i 2) = some b)
    (path : Descends (rawMove g key) (i::Γ) rootCtx (.port i 2) (locals ++ i::Γ) ctx e)
    (notCut : isCut g key i Γ locals ctx e = false) : headKept g i j e = true := by
  obtain ⟨k,t,hit,small⟩ := path.read body
  exact NativeKeyedBodyHeads.head_of_compatible wf live body
    (NativeKeyedPrefixDemand.pair_compatible_of_empty_read empty rootCtx ctx) hit small notCut

private theorem seen [DecidableEq K] {key : Nat → Tag → K}
    (hit : rawRead g key (k+1) env ctx e = some t) :
    ∃ n s tag, Readback.mate g e = some (.port n s) ∧ Readback.label g n = some tag := by
  have used : (rawMove g key e ctx).1 ≠ .stuck := by
    intro h
    obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    rw [step] at h
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step,h] at hit
    contradiction
  cases mate : Readback.mate g e with
  | none => exact (used (by simp [rawMove,mate])).elim
  | some ep => cases ep with
    | pin => exact (used (by simp [rawMove,mate])).elim
    | port n slot =>
      cases lab : Readback.label g n with
      | some tag => exact ⟨n,slot,tag,rfl,lab⟩
      | none => exact (used (by simp [rawMove,mate,lab,NativeBalancedFanRead.action,
          NativeOrdinaryComponentRead.classify])).elim

/-- An outside cursor cannot enter the active lambda at its principal
through the app's function port, nor bind an absent owner. -/
private theorem no_lam [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (live : ActiveAt nativeSignature g i j .lam .app)
    (eOutside : e ≠ .port j 0) (envOutside : i ∉ env)
    (mate : Readback.mate g e = some (.port i slot))
    (hit : rawRead g key (k+1) env ctx e = some t) : False := by
  have lab := ReadbackSockets.label_of_mem reg live.2.1
  rcases slot with _|_|s
  · exact eOutside (unique_mate reg.unique (PassiveReadNormal.mate_wire mate).symm live.2.2.2.2.2)
  · simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,mate,lab,Option.map_some,
      NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
    split at hit <;> try contradiction
    rename_i idx found
    have member : idx ∈ positions env i := by rw [found]; exact .head _
    exact envOutside (List.mem_of_getElem? (NativeKeyedBetaBody.positions_at member))
  · simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,mate,lab,Option.map_some,
      NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
    contradiction

/-- Entering an active APP from a read necessarily visits its old argument
as a proper source subtree at the same current context. -/
private theorem app_argument [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (live : ActiveAt nativeSignature g i j .lam .app)
    (mate : Readback.mate g e = some (.port j slot))
    (hit : rawRead g key (k+1) env ctx e = some t) :
    ∃ a, rawRead g key k env ctx (.port j 1) = some a ∧ a.treeSize < t.treeSize := by
  have lab := ReadbackSockets.label_of_mem reg live.2.2.1
  rcases slot with _|_|_|slot <;>
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,mate,lab,Option.map_some,
      NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit <;> try contradiction
  obtain ⟨f,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨a,old,rfl⟩ := Option.map_eq_some_iff.mp rest
  exact ⟨a,old,by simp only [Term.treeSize]; omega⟩

/-- A successful walk no larger than a stack-insulated operand cannot
reach the selected APP. Otherwise its proper child would reread the
same operand cursor at a strictly smaller source size. -/
private theorem safe_of_size [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (empty : rawRead g key rootFuel initialEnv (fun _ => []) (.port j 1) = some a)
    (outside : e ≠ .port j 0) (fresh : i ∉ env)
    (hit : rawRead g key fuel env ctx e = some t) (small : t.treeSize ≤ a.treeSize) :
    ReadSafe g key i j fuel ctx e := by
  have reg := Regular.of_wellFormed wf
  induction fuel generalizing e env ctx t with
  | zero => trivial
  | succ k ih =>
    obtain ⟨n,slot,tag,mate,label⟩ := seen hit
    have ni : n ≠ i := by
      intro same
      subst n
      exact no_lam reg live outside fresh mate hit
    have nj : n ≠ j := by
      intro same
      subst n
      obtain ⟨arg,rd,less⟩ := app_argument reg live mate hit
      have old := NativeKeyedPrefixDemand.replay_of_empty empty ctx
      have size := NativeKeyedReadCursorObstruction.same_size_at_cursor old rd
      omega
    have kept : headKept g i j e = true := by simp [headKept,mate,label,ni,nj]
    have children := NativeKeyedBetaBody.children_away (key := key) (ctx := ctx) kept
    have absent {p : Endpoint} (outside : p.away i j) : p ≠ .port j 0 := by
      rintro rfl
      exact outside.2 rfl
    refine ⟨fun n s edge => ?_,?_⟩
    · rw [mate] at edge
      obtain ⟨rfl,rfl⟩ := Endpoint.port.inj (Option.some.inj edge)
      exact ⟨ni,nj⟩
    obtain ⟨v,next,mv⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    cases v <;> simp only [mv,Children] at children ⊢ <;>
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,mv] at hit
    case abstraction n' =>
      obtain ⟨b,yes,rfl⟩ := Option.map_eq_some_iff.mp hit
      have fresh' : i ∉ n'::env := fun h => (List.mem_cons.mp h).elim
        (fun eq => children.1 eq.symm) fresh
      exact ⟨children,ih (absent children) fresh' yes (by simp only [Term.treeSize] at small; omega)⟩
    case application f a' =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      simp only [Term.treeSize] at small
      exact ⟨⟨children.1,ih (absent children.1) fresh left (by omega)⟩,
        ⟨children.2,ih (absent children.2) fresh right (by omega)⟩⟩
    case follow q =>
      exact ⟨children,ih (absent children) fresh hit small⟩

/-- At a real active APP, an operand that can be read from empty stacks
provides both cross-context compatibility and outside-only operand safety
for any successful old operand read at the same fuel. The lexical
environment must exclude the soon-retired lambda; this is the existing
exterior invariant, not a global no-reentry assumption. -/
theorem argument_safe [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (empty : rawRead g key fuel initialEnv (fun _ => []) (.port j 1) = some a)
    (operand : rawRead g key fuel Γ ctx (.port j 1) = some b) (fresh : i ∉ Γ) :
    ReadSafe g key i j fuel ctx (.port j 1) := by
  have same := NativeKeyedReadCursorObstruction.same_size_at_cursor
    (NativeKeyedPrefixDemand.replay_of_empty empty ctx) operand
  exact safe_of_size wf live empty (by simp) fresh operand (Nat.le_of_eq same.symm)


private theorem descend_append
    (first : Descends m env ctx e innerEnv innerCtx q)
    (last : Descends m innerEnv innerCtx q finalEnv finalCtx z) :
    Descends m env ctx e finalEnv finalCtx z := by
  induction first with
  | here => exact last
  | lam step _ ih => exact .lam step (ih last)
  | fn step _ ih => exact .fn step (ih last)
  | arg step _ ih => exact .arg step (ih last)
  | follow step _ ih => exact .follow step (ih last)

/-- If both the real body and argument are readable from empty stacks,
the only local non-direct beta Core condition still to supply is
lexical index transport at each substituted occurrence. The two
empty-stack observations are on the actual old graph. -/
theorem core_of_empty [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (bodyEmpty : rawRead g key rootFuel bodyEnv (fun _ => []) (.port i 2) = some bodyTerm)
    (oldBody : rawRead g key rootFuel (i::Γ) bodyCtx (.port i 2) = some root)
    (argEmpty : rawRead g key argFuel argEnv (fun _ => []) (.port j 1) = some argTerm)
    (oldArg : rawRead g key argFuel Γ argCtx (.port j 1) = some arg)
    (fresh : i ∉ Γ)
    (renames : ∀ {locals ctx e},
      Descends (rawMove g key) (i::Γ) bodyCtx (.port i 2) (locals ++ i::Γ) ctx e →
      isCut g key i Γ locals ctx e = true →
      NativeKeyedBetaLeaf.RenameSafe (rawMove g key) argFuel
        (fun n => locals.length+n) Γ (locals ++ Γ) ctx (.port j 1)) :
    NativeKeyedUseSurvival.Core g key i j Γ argFuel argCtx rootFuel [] bodyCtx (.port i 2) := by
  have go {k locals ctx e v}
      (path : Descends (rawMove g key) (i::Γ) bodyCtx (.port i 2) (locals ++ i::Γ) ctx e)
      (read : rawRead g key k (locals ++ i::Γ) ctx e = some v) :
      NativeKeyedUseSurvival.Core g key i j Γ argFuel argCtx k locals ctx e := by
    induction k generalizing locals ctx e v with
    | zero => trivial
    | succ k ih =>
      by_cases cut : isCut g key i Γ locals ctx e = true
      · simp only [NativeKeyedUseSurvival.Core,if_pos cut]
        have comp := NativeKeyedPrefixDemand.pair_compatible_of_empty_read argEmpty argCtx ctx
        have atUse := NativeKeyedBetaBody.compatible_read comp oldArg
        exact ⟨comp,argument_safe wf live argEmpty atUse fresh,renames path cut⟩
      · have kept := descendant_head wf live bodyEmpty oldBody path (Bool.eq_false_iff.mpr cut)
        simp only [NativeKeyedUseSurvival.Core,if_neg cut]
        refine ⟨kept,?_⟩
        obtain ⟨view,next,mv⟩ : ∃ view next, rawMove g key e ctx = (view,next) := ⟨_,_,rfl⟩
        cases view <;> simp only [mv] <;>
          simp only [rawRead,NativeBalancedFanRead.decode.eq_2,mv] at read
        case neg.abstraction n =>
          obtain ⟨b,child,_⟩ := Option.map_eq_some_iff.mp read
          exact ih (locals := n::locals) (descend_append path (.lam mv .here)) child
        case neg.application f a =>
          obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp read
          obtain ⟨arg,right,_⟩ := Option.map_eq_some_iff.mp rest
          exact ⟨ih (descend_append path (.fn mv .here)) left,
            ih (descend_append path (.arg mv .here)) right⟩
        case neg.follow q =>
          exact ih (descend_append path (.follow mv .here)) read
  exact go (locals := []) .here oldBody

end S8S10.PortOrigin.NativeKeyedBetaEmptySupport
