import S8S10.FiniteNativeReplayCore
import S8S10.NativeCommReachableRoot
import S8S10.NativeAnnLayerAdapter

namespace S8S10.PortOrigin.NativeFanPublicTrace

open Schedule (Trace)
open SourceTableSemantics (Reader Fires)
open NativeRetainedFanNames (key labelKey)
open NativeCommReachableRoot (Reads FrontCompatible)
open LampingReadbackConstruction (ForkKey)

/-- Separate semantic obligations at the actual source of an ANN/COMM edge.
These are not asserted to follow from a public reader's selecting report. -/
def Gate (r : RefState) (f : Frame) : Prop :=
  (f.action = actionOf .dupPos .dupNeg true ∧
    key r f.positiveId .dupPos = key r f.negativeId .dupNeg) ∨
  (f.action = CommInstalledPorts.comm ∧ FrontCompatible r f)

/-- The original public firing relation, with an additional explicit gate.
Keeping both conjuncts on the same edge fixes the exact intermediate state. -/
def CheckedFire (R : Reader) (source : Term) (r : RefState) (f : Frame) (u : RefState) : Prop :=
  Fires R source r f u ∧ Gate r f

theorem forget (path : Trace (CheckedFire R source) fs r u) :
    Trace (Fires R source) fs r u := by
  induction path with
  | nil => exact .nil
  | cons edge _ ih => exact .cons edge.1 ih

private theorem trace_last (path : Trace E (fs ++ [f]) s u) :
    ∃ r, Trace E fs s r ∧ E r f u := by
  induction fs generalizing s with
  | nil => cases path with | cons edge tail => cases tail; exact ⟨_,.nil,edge⟩
  | cons a fs ih =>
    cases path with
    | cons edge tail =>
      obtain ⟨r,pre,last⟩ := ih tail
      exact ⟨r,.cons edge pre,last⟩

private theorem before (fire : RefFire o r f u) : r = ⟨f.before,u.past.tail⟩ := by
  cases fire; rfl

/-- The fixed replay recovers this literal public edge's source state,
not an arbitrary intermediate state chosen for a separate gate trace. -/
theorem replay_edge (pre : Trace (Fires R source) priorFrames (refInit A source) r)
    (edge : Fires R source r f u) :
    ∃ o, Trace (RefFire o) priorFrames (refInit A source) r ∧ RefFire o r f u := by
  obtain ⟨o,run⟩ := FiniteNativeReplay.fixed (pre.append (.cons edge .nil))
  obtain ⟨s,prior,last⟩ := trace_last run
  obtain ⟨b,native⟩ := edge.1
  have same : s = r := (before last).trans (before native).symm
  subst s
  exact ⟨o,prior,last⟩

/-- At an actual closed-source ANN, equal optional keys are witnessed by
one decoded key; equality here cannot be two failed decodes. -/
theorem ann_contact_key (closed : source.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A source) r)
    (fire : RefFire o r f u) (ann : f.action = actionOf .dupPos .dupNeg true)
    (same : key r f.positiveId .dupPos = key r f.negativeId .dupNeg) :
    ∃ name, key r f.positiveId .dupPos = some name ∧ key r f.negativeId .dupNeg = some name := by
  have live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .dupPos .dupNeg := by
    have h : ActiveAt nativeSignature r.net f.positiveId f.negativeId
        f.action.positive f.action.negative := by cases fire; assumption
    simpa only [ann,actionOf] using h
  obtain ⟨_,name,_,_,_,_,hit⟩ :=
    (NativeRetainedFanNames.refFire_decodes closed pre fire).1 live.2.1 (.inl rfl)
  exact ⟨name,hit,same ▸ hit⟩

/-- One actual public ANN/COMM after any actual public prefix. Decoder
existence and well-formedness follow from the closed compiled source. -/
theorem root_equiv_step (closed : source.Closed)
    (pre : Trace (Fires R source) priorFrames (refInit A source) r)
    (edge : CheckedFire R source r f u)
    (ctx : FanContext.Context (Option ForkKey)) : Reads r ctx term ↔ Reads u ctx term := by
  obtain ⟨o,prior,fire⟩ := replay_edge pre edge.1
  rcases edge.2 with ⟨ann,same⟩ | ⟨comm,gate⟩
  · obtain ⟨name,pos,neg⟩ := ann_contact_key closed prior.steps fire ann same
    exact NativeAnnLayerAdapter.fire_actual_root_equiv
      (reference_compiled_wellFormed closed prior.steps) fire ann
      (by simpa [labelKey,LampingReadbackConstruction.nativeFan] using pos.trans neg.symm) ctx
  · exact NativeCommReachableRoot.root_equiv closed prior.steps fire comm gate ctx

/-- Any finite run consisting entirely of certified public ANN/COMM
edges preserves finite keyed whole-root readability in both directions.
The preceding public prefix may contain arbitrary structural actions. -/
theorem root_equiv_trace (closed : source.Closed)
    (pre : Trace (Fires R source) priorFrames (refInit A source) r)
    (run : Trace (CheckedFire R source) fs r u)
    (ctx : FanContext.Context (Option ForkKey)) : Reads r ctx term ↔ Reads u ctx term := by
  induction run generalizing priorFrames with
  | nil => exact Iff.rfl
  | cons edge _ ih =>
    exact (root_equiv_step closed pre edge ctx).trans
      (ih (pre.append (.cons edge.1 .nil)))

/-- Certificates indexed by the actual public trace, so each gate refers
to that trace's own intermediate state and frame. -/
inductive Gates : {fs : List Frame} → {r u : RefState} → Trace (Fires R source) fs r u → Prop where
  | nil : Gates (.nil (s := r))
  | cons {edge : Fires R source r f v} {tail : Trace (Fires R source) fs v u}
      (gate : Gate r f) (rest : Gates tail) : Gates (.cons edge tail)

theorem certify (run : Trace (Fires R source) fs r u) (checks : Gates run) :
    Trace (CheckedFire R source) fs r u := by
  induction checks with
  | nil => exact .nil
  | cons gate _ ih => exact .cons ⟨by assumption,gate⟩ ih

/-- Pointwise key certificates compose along the literal public trace. -/
theorem Gates.append {left : Trace (Fires R source) fs r v}
    {right : Trace (Fires R source) gs v u} (a : Gates left) (b : Gates right) :
    Gates (left.append right) := by
  induction a with
  | nil => exact b
  | cons gate _ ih => exact .cons (edge := by assumption) gate (ih b)

/-- Direct consumer of an unmodified public trace with pointwise, separate
key certificates. No condition is imposed on alternative schedules. -/
theorem root_equiv_public_trace (closed : source.Closed)
    (pre : Trace (Fires R source) priorFrames (refInit A source) r)
    (run : Trace (Fires R source) fs r u) (checks : Gates run)
    (ctx : FanContext.Context (Option ForkKey)) : Reads r ctx term ↔ Reads u ctx term :=
  root_equiv_trace closed pre (certify run checks) ctx

/-- A useful gate constructor: actual front=false discharges the entire
COMM key obligation, without comparing the two keys. -/
theorem gate_comm_nonfront (comm : f.action = CommInstalledPorts.comm)
    (nonfront : (ResidualRequests.requestAt r f.negativeId).map (·.front) = some false) : Gate r f := by
  refine Or.inr ⟨comm,?_⟩
  intro front
  rw [nonfront] at front
  cases front

end S8S10.PortOrigin.NativeFanPublicTrace
