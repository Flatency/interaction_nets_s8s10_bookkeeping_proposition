import S8S10.NativeKeyedBetaScopeDemand
import S8S10.NativeAnnLastRetained

namespace S8S10.PortOrigin.NativeKeyedBetaEmptySupport.Regression

open NativeAnnLastWitness (s2 s3 f2 closed fire0 fire1 fire2 Blocked)
open NativeBalancedFanRead (rawRead rawMove)
open NativeRetainedFanNames (labelKey)
open NativeKeyedBodyHeads (Descends)
open LampingReadbackConstruction (ForkKey)
open NativeReadCorridorTransfer (Move)

private abbrev key := labelKey s2
private abbrev ctx : FanContext.Context (Option ForkKey) := fun _ => []
private def next₁ := (rawMove s2.net key (.port 12 2) ctx).2
private def next₂ := (rawMove s2.net key (.port 15 0) next₁).2

private inductive LinearBody (m : Move K) : FanContext.Context K → Endpoint → Prop where
  | leaf (view : (m e st).1 = .binder n) : LinearBody m st e
  | follow (view : m e st = (.follow q,out)) (rest : LinearBody m out q) : LinearBody m st e

private theorem same_env (body : LinearBody m fromCtx e) (path : Descends m env fromCtx e later st p) : later = env := by
  induction body generalizing env later st p with
  | leaf view =>
    cases path with
    | here => rfl
    | lam h _ | fn h _ | arg h _ | follow h _ => rw [h] at view; cases view
  | follow view _ ih =>
    cases path with
    | here => rfl
    | lam h _ | fn h _ | arg h _ => rw [h] at view; cases view
    | follow h path =>
      rw [h] at view
      cases view
      exact ih path

private theorem route : LinearBody (rawMove s2.net key) ctx (.port 12 2) :=
  .follow (show rawMove s2.net key (.port 12 2) ctx = (.follow (.port 15 0),next₁) from rfl)
    (.follow (show rawMove s2.net key (.port 15 0) next₁ = (.follow (.port 14 1),next₂) from rfl)
      (.leaf (show (rawMove s2.net key (.port 14 1) next₂).1 = .binder 12 from rfl)))

/-- This particular body, not merely its whole root, needs keyed traversal;
the ordinary reader fails at the middle positive principal at every budget. -/
theorem body_ordinary_unreadable (fuel : Nat) (env : List Nat) :
    DemandTransparentRead.readAt s2.net fuel env (.port 12 2) = none :=
  (show Blocked (DemandTransparentRead.view s2.net) (.port 12 2) from .follow rfl (.stuck rfl)).transparent fuel env

private theorem body_read : rawRead s2.net key 30 [12,3,2,1] ctx (.port 12 2) = some (.var 0) := by
  decide +kernel
private theorem arg_read : rawRead s2.net key 30 [3,2,1] ctx (.port 8 1) = some (.var 1) := by
  decide +kernel

/-- The exact selected-use argument is installed by the actual first
post-copy non-direct β. Empty-stack old reads and the actual body spine
derive all support; the post-read is not computed. -/
theorem installed : ∃ fuel, rawRead s3.net (labelKey s3) fuel [3,2,1] ctx (.port 7 1) = some (.var 1) := by
  have wf := fire1.wellFormed (fire0.wellFormed (compileRoot_wellFormed _ _ closed))
  have nonidentity : ¬ s2.net.HasWire (.port 12 1) (.port 12 2) := by unfold Net.HasWire; decide +kernel
  have result : s2.net.HasWire (.port 8 2) (.port 7 1) := by unfold Net.HasWire; decide +kernel
  exact NativeKeyedBetaScopeDemand.firing_body (r := s2) (f := f2) wf fire2 rfl nonidentity
    body_read body_read arg_read arg_read (by decide)
    (by
      intro locals current endpoint path cut n seen
      have same := same_env route path
      have count := congrArg List.length same
      have nil : locals = [] := by simpa using count
      simp [nil]) result (by decide)


/-- The actual argument consults owner 2. Extra owner 3, even though
already in the environment, is unqueried and does not change readability.
The new de Bruijn index accounts for the inserted frame. -/
theorem unused_frame : rawRead s2.net key 30 [3,3,2,1] ctx (.port 8 1) = some (.var 2) := by
  have avoid : ∀ n ∈ NativeKeyedBetaScopeDemand.queried (rawMove s2.net key) 30 ctx (.port 8 1),
      n ∉ ([3] : List Nat) := by
    change ∀ n ∈ ([2] : List Nat), n ∉ ([3] : List Nat)
    simp
  exact (NativeKeyedBetaScopeDemand.rename_read_iff (add := [3]) arg_read).mpr avoid

/-- Inserting a second occurrence of the actually queried owner blocks
this local old argument. The inserted environment is an isolated
diagnostic, not asserted to be reached by an admitted public trace. -/
theorem queried_frame_blocks (fuel : Nat) : rawRead s2.net key fuel [2,3,2,1] ctx (.port 8 1) = none := by
  have collision : ∃ n ∈ NativeKeyedBetaScopeDemand.queried (rawMove s2.net key) 30 ctx (.port 8 1),
      n ∈ ([2] : List Nat) := by
    change ∃ n ∈ ([2] : List Nat), n ∈ ([2] : List Nat)
    exact ⟨2,.head _,.head _⟩
  exact NativeKeyedBetaScopeDemand.rename_read_blocked_all (add := [2]) arg_read collision fuel

end S8S10.PortOrigin.NativeKeyedBetaEmptySupport.Regression
