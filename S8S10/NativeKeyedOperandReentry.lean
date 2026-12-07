import S8S10.NativeKeyedBetaEmptySupport
import S8S10.NativeKeyedBetaFrontier

namespace S8S10.PortOrigin.NativeKeyedOperandReentry
open NativeBalancedFanRead (rawRead rawMove)
open NativeKeyedBetaLeaf (ReadSafe)
open NativeKeyedBetaFrontier (count)
open NativeBetaBodySubstitution (headKept)
open NativeReadCorridorTransfer (Children)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedBetaEmptySupport (seen no_lam app_argument)

private theorem count_of_safe [DecidableEq K] {key : Nat → Tag → K}
    (safe : ReadSafe g key i j fuel ctx e) : count g key j fuel ctx e = 0 := by
  induction fuel generalizing ctx e with
  | zero => rfl
  | succ k ih =>
    have away : Readback.mate g e ≠ some (.port j 2) := fun h => (safe.1 j 2 h).2 rfl
    simp only [count,if_neg away]
    obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    have children := safe.2
    cases v <;> simp only [step] at children ⊢
    all_goals first
      | exact ih children.2
      | simp only [ih children.1.2,ih children.2.2,Nat.add_zero]
      | rfl

private theorem result_of_read [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (mate : Readback.mate g e = some (.port j slot))
    (hit : rawRead g key (k+1) env ctx e = some t) : slot = 2 := by
  have lab := ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.2.1
  rcases slot with _|_|_|s
  · simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,mate,lab,Option.map_some,
      NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
    contradiction
  · simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,mate,lab,Option.map_some,
      NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
    contradiction
  · rfl
  · simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,mate,lab,Option.map_some,
      NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
    contradiction

private theorem safe_of_count [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (outside : e ≠ .port j 0) (fresh : i ∉ Γ)
    (hit : rawRead g key fuel Γ ctx e = some t)
    (zero : count g key j fuel ctx e = 0) : ReadSafe g key i j fuel ctx e := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  induction fuel generalizing e Γ ctx t with
  | zero => trivial
  | succ k ih =>
    obtain ⟨n,slot,tag,mate,lab⟩ := seen hit
    have noResult : Readback.mate g e ≠ some (.port j 2) := by
      intro yes
      simp only [count,if_pos yes] at zero
      contradiction
    have ni : n ≠ i := by
      rintro rfl
      exact no_lam reg live outside fresh mate hit
    have nj : n ≠ j := by
      rintro rfl
      exact noResult (result_of_read wf live mate hit ▸ mate)
    have kept : headKept g i j e = true := by simp [headKept,mate,lab,ni,nj]
    have kids := NativeKeyedBetaBody.children_away (key := key) (ctx := ctx) kept
    have noFn {p : Endpoint} (away : p.away i j) : p ≠ .port j 0 := by
      rintro rfl
      exact away.2 rfl
    refine ⟨fun x s eq => ?_,?_⟩
    · rw [mate] at eq
      obtain ⟨rfl,rfl⟩ := Endpoint.port.inj (Option.some.inj eq)
      exact ⟨ni,nj⟩
    obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    cases v <;> simp only [step,Children] at kids ⊢ <;>
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit <;>
      simp only [count,if_neg noResult,step] at zero
    case abstraction own =>
      obtain ⟨body,child,_⟩ := Option.map_eq_some_iff.mp hit
      have absent : i ∉ own :: Γ := fun h => (List.mem_cons.mp h).elim
        (fun eq => kids.1 eq.symm) fresh
      exact ⟨kids,ih (noFn kids) absent child zero⟩
    case application f a =>
      obtain ⟨fn,left,more⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,_⟩ := Option.map_eq_some_iff.mp more
      exact ⟨⟨kids.1,ih (noFn kids.1) fresh left (by omega)⟩,
        ⟨kids.2,ih (noFn kids.2) fresh right (by omega)⟩⟩
    case follow q => exact ⟨kids,ih (noFn kids) fresh hit zero⟩

/-- For a successful outside operand, avoiding the retired pair is exactly
zero occurrences of the selected APP in the finite keyed observation.
There is no empty-stack read or old/new itinerary comparison. -/
theorem safe_iff_count_zero [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (fresh : i ∉ Γ)
    (hit : rawRead g key fuel Γ ctx (.port j 1) = some t) :
    ReadSafe g key i j fuel ctx (.port j 1) ↔ count g key j fuel ctx (.port j 1) = 0 :=
  ⟨count_of_safe,safe_of_count wf live (by simp) fresh hit⟩

/-- At any actually reached APP.result return, every read of the old
argument in the arriving context is strictly smaller than the original
operand. Both fuel and lexical environment can differ. -/
theorem returning_operand_smaller [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (root : rawRead g key fuel Γ ctx (.port j 1) = some t)
    (path : Descends (rawMove g key) Γ ctx (.port j 1) env other e)
    (returns : Readback.mate g e = some (.port j 2))
    (observed : rawRead g key anyFuel anyEnv other (.port j 1) = some a) :
    a.treeSize < t.treeSize := by
  obtain ⟨k,body,hit,small⟩ := path.read root
  cases k with
  | zero => contradiction
  | succ k =>
    obtain ⟨smaller,old,less⟩ := app_argument (.of_wellFormed wf) live returns hit
    have same := NativeKeyedReadCursorObstruction.same_size_at_cursor observed old
    omega

/-- A nonzero outermost count is witnessed by an actual old path to the
selected APP.result. No term recognition is needed for this direction. -/
theorem return_of_nonzero [DecidableEq K] {key : Nat → Tag → K}
    (positive : count g key j fuel ctx e ≠ 0) (Γ : List Nat) :
    ∃ env other q, Descends (rawMove g key) Γ ctx e env other q ∧
      Readback.mate g q = some (.port j 2) := by
  induction fuel generalizing Γ ctx e with
  | zero => exact (positive rfl).elim
  | succ k ih =>
    by_cases select : Readback.mate g e = some (.port j 2)
    · exact ⟨Γ,ctx,e,.here,select⟩
    · simp only [count,if_neg select] at positive
      obtain ⟨view,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      cases view <;> simp only [step] at positive
      case neg.stuck => exact (positive rfl).elim
      case neg.binder => exact (positive rfl).elim
      case neg.abstraction n =>
        obtain ⟨env,other,q,path,atApp⟩ := ih positive (n::Γ)
        exact ⟨env,other,q,.lam step path,atApp⟩
      case neg.application f a =>
        by_cases empty : count g key j k next f = 0
        · have right : count g key j k next a ≠ 0 := by omega
          obtain ⟨env,other,q,path,atApp⟩ := ih right Γ
          exact ⟨env,other,q,.arg step path,atApp⟩
        · obtain ⟨env,other,q,path,atApp⟩ := ih empty Γ
          exact ⟨env,other,q,.fn step path,atApp⟩
      case neg.follow q =>
        obtain ⟨env,other,q',path,atApp⟩ := ih positive Γ
        exact ⟨env,other,q',.follow step path,atApp⟩

/-- It is enough to give a size lower bound only at the actual
returning stacks. The argument need not decode uniformly over stacks. -/
theorem safe_of_return_bound [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (fresh : i ∉ Γ)
    (root : rawRead g key fuel Γ ctx (.port j 1) = some t)
    (bound : ∀ {env other q}, Descends (rawMove g key) Γ ctx (.port j 1) env other q →
      Readback.mate g q = some (.port j 2) →
      ∃ k E u, rawRead g key k E other (.port j 1) = some u ∧ t.treeSize ≤ u.treeSize) :
    ReadSafe g key i j fuel ctx (.port j 1) := by
  apply (safe_iff_count_zero wf live fresh root).mpr
  by_cases nz : count g key j fuel ctx (.port j 1) = 0
  · exact nz
  · obtain ⟨_,_,_,path,selected⟩ := return_of_nonzero nz Γ
    obtain ⟨_,_,_,seen,large⟩ := bound path selected
    have small := returning_operand_smaller wf live root path selected seen
    omega

end S8S10.PortOrigin.NativeKeyedOperandReentry
