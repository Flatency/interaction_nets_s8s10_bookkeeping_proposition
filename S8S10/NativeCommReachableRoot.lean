import S8S10.NativeRetainedFanDecodeCore
import S8S10.NativeCommNonfrontIsolation
import S8S10.NativeCommFrontAlignment

namespace S8S10.PortOrigin.NativeCommReachableRoot

open NativeRetainedFanNames (record key labelKey)
open LampingReadbackConstruction (ForkKey fork)
open CommInstalledPorts (comm)

/-- Finite whole-root readback in the actual retained-key annotation. -/
def Reads (r : RefState) (ctx : FanContext.Context (Option ForkKey)) (term : Term) : Prop :=
  ∃ fuel, NativeBalancedFanRead.rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some term

private theorem active (fire : RefFire o r f u) (act : f.action = comm) :
    ActiveAt nativeSignature r.net f.positiveId f.negativeId .dupPos .dupNeg := by
  have prior : ActiveAt nativeSignature r.net f.positiveId f.negativeId
      f.action.positive f.action.negative := by cases fire; assumption
  simpa only [act,comm,actionOf] using prior

/-- The actual negative residual request supplies the front condition;
producer-tree and key decoding existence are derived from the real prefix. -/
theorem root_equiv_nonfront (closed : source.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A source) r)
    (fire : RefFire o r f u) (act : f.action = comm)
    (nonfront : (ResidualRequests.requestAt r f.negativeId).map (·.front) = some false)
    (ctx : FanContext.Context (Option ForkKey)) : Reads r ctx term ↔ Reads u ctx term := by
  have live := active fire act
  obtain ⟨x,p,d,left,px,_,_⟩ := (NativeRetainedFanNames.refFire_decodes closed pre fire).1 live.2.1 (.inl rfl)
  obtain ⟨y,q,e,right,qy,request,_⟩ := (NativeRetainedFanNames.refFire_decodes closed pre fire).1 live.2.2.1 (.inr rfl)
  have bit : e.front = false := by simpa only [request,Option.map_some,Option.some.injEq] using nonfront
  rw [bit] at qy
  exact NativeCommNonfrontIsolation.root_equiv_nonfront
    (reference_compiled_wellFormed closed pre) fire act left right px qy ctx

/-- Front requests retain an explicit distinction between their actual
recovered keys. No public pairing/report theorem is asserted here. -/
theorem root_equiv_front_distinct (closed : source.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A source) r)
    (fire : RefFire o r f u) (act : f.action = comm)
    (front : (ResidualRequests.requestAt r f.negativeId).map (·.front) = some true)
    (distinct : key r f.positiveId .dupPos ≠ key r f.negativeId .dupNeg)
    (ctx : FanContext.Context (Option ForkKey)) : Reads r ctx term ↔ Reads u ctx term := by
  have live := active fire act
  obtain ⟨x,p,d,left,px,_,kp⟩ := (NativeRetainedFanNames.refFire_decodes closed pre fire).1 live.2.1 (.inl rfl)
  obtain ⟨y,q,e,right,qy,request,kq⟩ := (NativeRetainedFanNames.refFire_decodes closed pre fire).1 live.2.2.1 (.inr rfl)
  have bit : e.front = true := by simpa only [request,Option.map_some,Option.some.injEq] using front
  rw [bit] at qy
  have ne : p ≠ q := by intro same; apply distinct; rw [kp,kq,same]
  exact NativeCommFrontAlignment.root_equiv
    (reference_compiled_wellFormed closed pre) fire act left right px qy ne ctx

/-- The remaining semantic gate concerns only front=true. Closed-source
reachability discharges decoding and well-formedness, but not this gate. -/
def FrontCompatible (r : RefState) (f : Frame) : Prop :=
  (ResidualRequests.requestAt r f.negativeId).map (·.front) = some true →
    key r f.positiveId .dupPos ≠ key r f.negativeId .dupNeg

theorem root_equiv (closed : source.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A source) r)
    (fire : RefFire o r f u) (act : f.action = comm) (gate : FrontCompatible r f)
    (ctx : FanContext.Context (Option ForkKey)) : Reads r ctx term ↔ Reads u ctx term := by
  have live := active fire act
  obtain ⟨_,_,d,_,_,request,_⟩ :=
    (NativeRetainedFanNames.refFire_decodes closed pre fire).1 live.2.2.1 (.inr rfl)
  cases bit : d.front with
  | false =>
    exact root_equiv_nonfront closed pre fire act (by rw [request]; exact congrArg some bit) ctx
  | true =>
    have front : (ResidualRequests.requestAt r f.negativeId).map (·.front) = some true := by
      rw [request]; exact congrArg some bit
    exact root_equiv_front_distinct closed pre fire act front (gate front) ctx

/-- Client interface after fixing one finite schedule's oracle. The oracle
witness reproduces this literal prefix and edge; it says nothing about
unrecorded schedules or the remaining front compatibility condition. -/
theorem root_equiv_replayed (closed : source.Closed)
    (replay : ∃ o, Schedule.Trace (RefFire o) fs (refInit A source) r ∧ RefFire o r f u)
    (act : f.action = comm) (gate : FrontCompatible r f)
    (ctx : FanContext.Context (Option ForkKey)) : Reads r ctx term ↔ Reads u ctx term := by
  obtain ⟨o,pre,fire⟩ := replay
  exact root_equiv closed pre.steps fire act gate ctx

private theorem trace_last
    (path : Schedule.Trace (RefFire o) (fs ++ [f]) s u) :
    ∃ r, Schedule.Trace (RefFire o) fs s r ∧ RefFire o r f u := by
  induction fs generalizing s with
  | nil =>
    cases path with
    | cons edge tail => cases tail; exact ⟨_,.nil,edge⟩
  | cons a fs ih =>
    cases path with
    | cons edge tail =>
      obtain ⟨r,pre,last⟩ := ih tail
      exact ⟨r,.cons edge pre,last⟩

/-- The replay premise is exactly the existential native trace returned by
FiniteNativeReplay.fixed for a report trace ending in this COMM frame.
The front gate remains a separate obligation at the recovered boundary. -/
theorem root_equiv_fixed_last (closed : source.Closed)
    (replay : ∃ o, Schedule.Trace (RefFire o) (fs ++ [f]) (refInit A source) u)
    (act : f.action = comm)
    (gate : ∀ o r, Schedule.Trace (RefFire o) fs (refInit A source) r →
      RefFire o r f u → FrontCompatible r f)
    (ctx : FanContext.Context (Option ForkKey)) :
    ∃ o r, Schedule.Trace (RefFire o) fs (refInit A source) r ∧ RefFire o r f u ∧
      (Reads r ctx term ↔ Reads u ctx term) := by
  obtain ⟨o,path⟩ := replay
  obtain ⟨r,pre,fire⟩ := trace_last path
  exact ⟨o,r,pre,fire,root_equiv closed pre.steps fire act (gate o r pre fire) ctx⟩

end S8S10.PortOrigin.NativeCommReachableRoot
