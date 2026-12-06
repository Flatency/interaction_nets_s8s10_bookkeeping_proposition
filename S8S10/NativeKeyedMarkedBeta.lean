import S8S10.NativeKeyedScopedBeta
import S8S10.FiniteSourceHistory

/-! Extract an actual marked source script from a supported physical β.
No independent search for a β path is used. -/
namespace S8S10.PortOrigin.NativeKeyedMarkedBeta

open Development (Marked)
open Source (Addr)
open FiniteSourceHistory (run step)
open NativeBalancedFanRead (rawRead)
open NativeRetainedFanNames (labelKey)
open NativeKeyedBetaFrontier (addresses FrontierBy)
open NativeKeyedScopedBeta (AtApp)

theorem run_append (s : Marked) (ps qs : List Addr) :
    run s (ps ++ qs) = (run s ps).bind (fun t => run t qs) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => simp [run,ih,Option.bind_assoc]

private theorem run_body (m : Development.Mark) (b : Marked) (ps : List Addr) :
    run (.lam m b) (ps.map (.body :: ·)) = (run b ps).map (.lam m) := by
  induction ps generalizing b with
  | nil => rfl
  | cons p ps ih =>
    simp [run,FiniteSourceHistory.step_body]
    cases h : step b p <;> simp [ih]

private theorem run_fn (m : Development.Mark) (f a : Marked) (ps : List Addr) :
    run (.app m f a) (ps.map (.fn :: ·)) = (run f ps).map (.app m · a) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp [run,FiniteSourceHistory.step_fn]
    cases h : step f p <;> simp [ih]

private theorem run_arg (m : Development.Mark) (f a : Marked) (ps : List Addr) :
    run (.app m f a) (ps.map (.arg :: ·)) = (run a ps).map (.app m f) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    simp [run,FiniteSourceHistory.step_arg]
    cases h : step a p <;> simp [ih]

/-- Replay this exact script from any marking of the old observation.
The marks of the new tree are computed by the actual source contractions. -/
def Replays (ps : List Addr) (t u : Term) : Prop :=
  ∀ h : Marked, h.erase = t → ∃ w, run h ps = some w ∧ w.erase = u

private theorem variable_replay (idx : Nat) : Replays [] (.var idx) (.var idx) :=
  fun s eq => ⟨s,rfl,eq⟩

private theorem lambda_replay (h : Replays ps t u) :
    Replays (ps.map (.body :: ·)) (.lam t) (.lam u) := by
  intro s native
  cases s with
  | var => cases native
  | app => cases native
  | lam m b =>
    obtain ⟨w,steps,eq⟩ := h b (Term.lam.inj native)
    exact ⟨.lam m w,by rw [run_body,steps]; rfl,congrArg Term.lam eq⟩

private theorem application_replay (left : Replays ps f g) (right : Replays qs a b) :
    Replays (ps.map (.fn :: ·) ++ qs.map (.arg :: ·)) (.app f a) (.app g b) := by
  intro s native
  cases s with
  | var => cases native
  | lam => cases native
  | app m sf sa =>
    obtain ⟨ofn,oarg⟩ := Term.app.inj native
    obtain ⟨lf,fl,feq⟩ := left sf ofn
    obtain ⟨ra,ar,aeq⟩ := right sa oarg
    exact ⟨.app m lf ra,by simp [run_append,run_fn,run_arg,fl,ar],
      by simp [Marked.erase,feq,aeq]⟩

private theorem root_replay (b a : Term) :
    Replays [[]] (.app (.lam b) a) (b.instantiate a) := by
  intro s native
  cases s with
  | var => cases native
  | lam => cases native
  | app m f arg =>
    obtain ⟨h,aeq⟩ := Term.app.inj native
    cases f with
    | var => cases h
    | app => cases h
    | lam n body =>
      have beq := Term.lam.inj h
      exact ⟨Development.inst body arg,rfl,by rw [Development.erase_inst,beq,aeq]⟩

/-- The exact addresses come from the actual old root traversal, stopping
at the first selected APP on each branch. They are proof data, not runtime
bookkeeping, and do not require a post-net read premise. -/
theorem root_from_frontier (wf : r.net.WellFormed nativeSignature [.neg]) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (nonidentity : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (hit : rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some t)
    (front : FrontierBy r.net (labelKey r) f.positiveId f.negativeId
      (AtApp r f.positiveId f.negativeId) fuel [] ctx (.pin 0)) :
    ∃ u outFuel, Replays (addresses r.net (labelKey r) f.negativeId fuel ctx (.pin 0)) t u ∧
      rawRead s.net (labelKey s) outFuel [] ctx (.pin 0) = some u := by
  apply NativeKeyedBetaFrontier.develop_with Replays variable_replay lambda_replay application_replay
    wf fire beta hit front _ trivial
  intro k env other q v atApp away read cert
  cases k with
  | zero => exact (show False from cert.2).elim
  | succ k =>
    obtain ⟨b,a,fuel,rfl,post⟩ := NativeKeyedScopedBeta.occurrence_root wf fire beta nonidentity
      (PassiveReadNormal.mate_wire atApp) away cert.1 read cert.2
    exact ⟨_,fuel,post,root_replay b a⟩

end S8S10.PortOrigin.NativeKeyedMarkedBeta
