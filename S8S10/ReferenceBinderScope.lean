import S8S10.ReferenceReadbackVerdict

namespace S8S10.PortOrigin.ReferenceBinderScope

open Lamping
open AG.Readback
open LampingPublicCriterion (TerminalGraph retained)

section
variable {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]

/-- Only the lexical comparison width of the lambda reported by the machine
is changed. In particular the existing port pairing has exactly its original type. -/
def widen [DecidableEq N] (g : Lamping.Graph.Net AG.signature N B W) (binder : N) :
    Lamping.Graph.Net AG.signature N B W where
  label n := ⟨(g.label n).sort,
    if n = binder ∧ (g.label n).sort = .op .lam then
      (Lamping.Graph.FiniteNames.all : List N).foldl
        (fun w i => if (g.label i).sort = .op .fan then max w ((g.label i).index + 1) else w) 0
    else (g.label n).index⟩
  wire := g.wire

theorem same_wire [DecidableEq N] (g : Lamping.Graph.Net AG.signature N B W) (binder : N)
    (e : AG.Endpoint g) : (widen g binder).wire e = g.wire e := rfl

theorem same_fan_level [DecidableEq N] (g : Lamping.Graph.Net AG.signature N B W)
    (binder i : N) (fan : (g.label i).sort = .op .fan) :
    ((widen g binder).label i).index = (g.label i).index := by
  have other : ¬ (i = binder ∧ (g.label i).sort = .op .lam) := fun h =>
    (by decide : AG.Kind.op .fan ≠ AG.Kind.op .lam) (fan.symm.trans h.2)
  simp only [widen,if_neg other]

variable [DecidableEq N] [DecidableEq B] [DecidableEq W]

/-- Replay Flatency's machine to the first ambiguous variable. Its scan
identifies the node at the end of the actual wire. -/
def firstAmbiguous (g : Lamping.Graph.Net AG.signature N B W) : Nat → MachineState g → Option N
  | 0,_ => none
  | k+1,s =>
    match machineStep g s with
    | .next after => firstAmbiguous g k after
    | .failed .ambiguousBinder =>
      match s.pending with
      | .read p context _ _ :: _ =>
        match scanOne g p context with
        | .terminal arrival .var _ => some arrival.1
        | _ => none
      | _ => none
    | _ => none
end

/-- Diagnostic for one ambiguity: compare all retained fan levels at the
reported lambda, then ask the same upstream machine to read the same wires. -/
def retry (graph : TerminalGraph) (fuel : Nat) : Option Lambda.Term :=
  (LampingReadbackConstruction.translate graph).bind fun net =>
    letI := net.nodeEquality
    letI := net.wireEquality
    let g := net.graph.net
    (firstAmbiguous g fuel (initialState g ())).bind fun binder =>
      match readbackFuel (widen g binder) () fuel with
      | .done t => some t
      | _ => none

open ReferenceReadbackVerdict (source value eager endpoint)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem retry_reads : retry (retained endpoint) 80 = some (LampingProjection.encode value) := by
  decide +kernel

private theorem no_fan_events (D : CompleteKeyReference.Reports) :
    SourceTraceDecisions.Unambiguous D eager source endpoint.past.reverse := by
  obtain ⟨_,raw⟩ := FiniteNativeReplay.fixed (ReferenceReadbackVerdict.halt D).1
  intro key d mem
  obtain ⟨_,f,_,_,_,split,pre,_,_,ev⟩ := TotalProducerPolicy.event_in_trace
    (g := compileRoot eager source) (base := CompleteKeySpecification.seed eager source) raw mem
  have ac := ((SourceTraceDecisions.event_iff (RefState.initialNet_of_steps pre.steps)).mp ev).1
  have inside : f ∈ endpoint.past.reverse := split ▸ List.mem_append_right _ List.mem_cons_self
  have plain := (List.all_eq_true.mp ReferenceReadbackVerdict.schedule.2) f inside
  rw [ac] at plain
  contradiction

/-- Every maximal schedule, for any choice of source reports, stops in
fourteen native steps. It reproduces both the original failure and the
successful scoped read. The source is used only to verify the output. -/
theorem every_schedule (D : CompleteKeyReference.Reports)
    (run : Schedule.MaximalRun (Schedule.Unlabelled (SourceTableSemantics.Fires (CompleteKeyReference.reader D) source))
      (refInit eager source) out) : ∃ z, out = some (14,z) ∧
    (∀ k, LampingReadbackConstruction.retainedRead (retained z) k = none) ∧
    retry (retained z) 80 = some (LampingProjection.encode value) ∧ source.NormalFormOf value := by
  have one := ReferenceReadbackVerdict.halt D
  have ct := ReferenceReadbackVerdict.closed
  obtain ⟨z,eq,decor,_⟩ := SourceTraceMeetings.schedules ct one (no_fan_events D) run
  refine ⟨z,by simpa only [List.length_reverse,ReferenceReadbackVerdict.schedule.1] using eq,?_⟩
  subst out
  cases run with
  | finite path _ =>
    obtain ⟨_,other,_⟩ := path.labels
    have same := (LampingPublicCriterion.retained_on_prefix ct other).trans
      (decor.trans (LampingPublicCriterion.retained_on_prefix ct one.1).symm)
    rw [same]
    exact ⟨ReferenceReadbackVerdict.unreadable,retry_reads,ReferenceReadbackVerdict.normalizes⟩

end S8S10.PortOrigin.ReferenceBinderScope
