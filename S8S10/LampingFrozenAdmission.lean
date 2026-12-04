import S8S10.LampingAdmissionAudit
import S8S10.FanFreeReadback
import S8S10.TwoCommReadbackExample
import S8S10.LampingNeededCertificate

namespace S8S10.PortOrigin.LampingFrozenAdmission

open TwoCommReadbackExample (source numeral closed)
open Schedule (Trace MaximalRun Terminal Unlabelled)
open LampingReferenceTraces (Accepts CorrectRoot)
open LampingBinderCut (admissible)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev seed := refInit allLAPP source

/-- A witness for one finite run. The permissibility of each actual decision
    is proved separately by the source audit. -/
private def witness : Oracle := fun r _ _ => !(r.past.length == 13 || r.past.length == 14)

private def after (k : Nat) := Nat.repeat (ReferenceDriver.tick witness) k seed

def endpoint := after 45

abbrev frames := endpoint.past.reverse
abbrev sites := TraceSourceJoin.contacts [] frames

private theorem witness_trace (n : Nat) : Trace (RefFire witness) (after n).past.reverse seed (after n) := by
  obtain ⟨_,path⟩ := ReferenceDriver.repeat_prefix witness n seed
  obtain ⟨fs,tr,_⟩ := path.labels
  have past := FixedReference.past_of_trace tr
  unfold after
  rw [past]
  simpa only [seed,refInit,List.append_nil,List.reverse_reverse] using tr

private theorem clear : NoActivePair nativeSignature endpoint.net := by
  apply (ref_terminal_iff witness endpoint).mp
  apply ReferenceDriver.next_none.mp
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

theorem commitments : sites.map (fun c => (c.state.past.length,c.answer)) =
    [(12,true),(13,false),(14,false),(15,true),(16,true),(17,true),
     (34,true),(35,true),(36,true),(37,true)] := by decide +kernel

/-- All ten choices satisfy the current source constraints, including their
    quantification over the legal histories of the input. -/
theorem allowed_run : Trace (SourceAllowedRuns.Allowed (admissible closed)) frames seed endpoint := by
  apply LampingAdmissionAudit.permitted (fuel := 1) closed (witness_trace 45)
  decide +kernel

def pending := after 36

theorem pending_history : ∃ o fs, Trace (RefFire o) fs seed pending ∧ fs.length = 36 :=
  ⟨witness,_,witness_trace 36,by decide +kernel⟩

/-- After the first 36 native interactions, even for a fixed waiting pair
    the current source observations admit both patches. -/
theorem both_at_36 : ∃ r p n fs, Trace (SourceAllowedRuns.Allowed (admissible closed))
    fs seed r ∧ fs.length = 36 ∧ HistoryOracle.LiveFan r p n ∧ ∀ d, admissible closed r p n d := by
  refine ⟨after 36,64,47,(after 36).past.reverse,?_,?_,?_,?_⟩
  · apply LampingAdmissionAudit.permitted (fuel := 1) closed (witness_trace 36)
    decide +kernel
  · decide +kernel
  · apply (First.mem_moves (after 36).net ⟨64,47,.dupPos,.dupNeg⟩).mp
    decide +kernel
  · intro d
    exact LampingAdmissionAudit.sound (c := ⟨after 36,64,47,d⟩) (fuel := 1)
      closed (witness_trace 36).steps (by cases d <;> decide +kernel)

theorem maximal : MaximalRun (Unlabelled (SourceAllowedRuns.Allowed (admissible closed))) seed
    (some (45,endpoint)) := by
  have count : frames.length = 45 := by decide +kernel
  refine .finite (count ▸ allowed_run.steps) ?_
  rintro s ⟨f,⟨o,fire⟩,_⟩
  exact (ref_terminal_iff o endpoint).mpr clear s ⟨f,fire⟩

theorem no_positive (n : Nat) : (n,.dupPos) ∉ endpoint.net.nodes := by
  have all : endpoint.net.nodes.all (fun v => v.2 != .dupPos) = true := by decide +kernel
  intro member
  exact Bool.noConfusion (List.all_eq_true.mp all (n,.dupPos) member)

private theorem unreadable : Readback.graphRoot? (graphOf endpoint.net) = none := by decide +kernel

theorem no_retained_result : ¬ ∃ v, FrontCopyTerminal.fanObservation.denotes endpoint v :=
  (FanFreeReadback.retained_failure_iff endpoint no_positive).mpr unreadable

/-- Even freely changing the keys or increasing the fuel of this family
    of fan-stack readers cannot recover a term at this endpoint. -/
theorem no_keyed_result [DecidableEq K] (keys : Nat → Option K) (fuel : Nat) (v : Term) :
    LineageRootObservation.read endpoint.net keys fuel ⟨[],fun _ => [],.pin 0⟩ ≠ some v := by
  intro found
  have ordinary : ReadsRoot endpoint.net v := ⟨fuel,FanFreeReadback.ordinary_of_keyed keys no_positive found⟩
  have root := (Readback.graphRoot_spec (graphOf endpoint.net) v).mp ordinary
  rw [unreadable] at root
  contradiction

/-- No choice of keys on this native terminal graph covers the root
    paths of any Lamping graph reachable from the closed input. -/
theorem no_path_certificate [DecidableEq K] (keys : Nat → Option K) :
    ¬ LampingTerminalPaths.Certificate source endpoint.net keys := by
  intro cert
  obtain ⟨v,k,hit,_⟩ := (LampingTerminalPaths.halt_iff keys closed (witness_trace 45).steps
    ((ref_terminal_iff witness endpoint).mpr clear)).mp cert
  exact no_keyed_result keys k v hit

theorem fails_needed_paths [DecidableEq K] (keys : Nat → Option K) :
    ¬ LampingNeededCertificate.CoversNeeded closed endpoint.net keys :=
  fun cover => no_path_certificate keys ((LampingNeededCertificate.certificate_iff keys closed
    (witness_trace 45).steps ((ref_terminal_iff witness endpoint).mpr clear)).mpr cover)

/-- Flatency's result supplies an independent root value. Native source
    observations alone admit a terminal run without any such value. -/
theorem counterexample : LampingProjection.LampingResult source (numeral 9) ∧
    MaximalRun (Unlabelled (SourceAllowedRuns.Allowed (admissible closed))) seed (some (45,endpoint)) ∧
    ¬ CorrectRoot FrontCopyTerminal.fanObservation source endpoint :=
  ⟨(LampingProjection.lampingResult_iff closed).mpr TwoCommReadbackExample.normalizes,maximal,
    fun ⟨v,reads,_⟩ => no_retained_result ⟨v,reads⟩⟩

/-- Every adequate reference using this observer must exclude the
    conjunction of these decisions along this run. -/
theorem excluded_by_adequacy (base : ReferenceAdequate meaning o FrontCopyTerminal.fanObservation) :
    ¬ Accepts o sites := by
  intro accepted
  have tr := (LampingReferenceTraces.replay_iff (LampingReferenceTraces.forget (witness_trace 45))).mpr accepted
  obtain ⟨v,reads,_⟩ := base.sound closed tr.steps ((ref_terminal_iff o endpoint).mpr clear)
  exact no_retained_result ⟨v,reads⟩

end S8S10.PortOrigin.LampingFrozenAdmission
