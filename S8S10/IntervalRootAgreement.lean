import S8S10.IntervalRoot
import S8S10.SoleFanPhysical
import S8S10.SoleFanTraceProjection

namespace S8S10.PortOrigin.IntervalRoot

open GroupedRequestMachine (Node init erase implementation)
open SoleFanAncestry (separate)
open GroupedReferenceProjection (Framed)
open GroupedRefinement (CoupledPrefix)

private def encode (k : SourceIntervalReadback.Key) : GroupedStackOrder.Key := (.source k.1,k.2)

private theorem injective : Function.Injective encode := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [encode] using h

private theorem queried_fan (visit : RootRequestAgreement.Queried g n) :
    ∃ tag, (n,tag) ∈ g.nodes ∧ SoleFanAncestry.Fan tag := by
  rcases visit with ⟨e,atFan⟩ | pos
  · have shape := PassiveReadNormal.geometry g e
    rw [atFan] at shape
    cases shape with
    | follow tagged _ => exact ⟨_,PassiveReadNormal.label_live tagged,.inr rfl⟩
  · exact ⟨_,PassiveReadNormal.label_live pos,.inl rfl⟩

/-- Every finite root traversal agrees, including a blocked traversal. Neither
    side is given the other's keys, a coupling hypothesis or a terminal answer. -/
theorem finite_read (closed : t.Closed) (run : Schedule.Trace Framed fs (init A t) raw)
    (sep : separate fs.reverse = true) (k : Nat) :
    SourceIntervalReadback.atFuel ⟨erase raw,fs.reverse⟩ k = GroupedKeyedObservation.atFuel (graphOf raw) k := by
  let r : RefState := ⟨erase raw,fs.reverse⟩
  let o : Oracle := fun _ _ _ => false
  have path := (SoleFanTraceProjection.coupled run sep o).reference.steps
  rw [GroupedKeyedObservation.representative raw (SoleFanTraceProjection.nodeIds run)]
  change (do
    guard (separate fs.reverse)
    LineageRootObservation.read (erase raw) (fun n => (SourceIntervalReadback.request? r n).map
      SourceIntervalReadback.key) k ⟨[],fun _ => [],.pin 0⟩) = _
  simp only [sep,guard,ite_true,pure,Pure.pure,bind,Option.bind]
  refine RootRequestAgreement.read_eq raw _ encode injective ?_ k [] (fun _ => []) (fun _ => [])
    (.pin 0) (fun _ => rfl)
  intro n visit
  obtain ⟨tag,live,fan⟩ := queried_fan visit
  obtain ⟨i,q,anc,src,actual⟩ := SoleFanPhysical.key_of_trace closed run sep live fan
  obtain ⟨j,p,anc',src',decoded,_⟩ := SourceIntervalReadback.request_of_steps closed path sep live fan
  have same : i = j := Option.some.inj (anc.symm.trans anc')
  subst j
  have sameQ : q = p := Option.some.inj (src.symm.trans src')
  subst p
  rw [actual,show SourceIntervalReadback.request? r n = some q from decoded]
  rfl

/-- Two schedules can allocate different identifiers and produce different
    histories. A common decorated graph quotient suffices to identify their
    decoded bindings at every traversal depth. -/
theorem read_across_schedules (closed : t.Closed)
    (left : Schedule.Trace Framed fs (init A t) g) (right : Schedule.Trace Framed hs (init A t) h)
    (lf : separate fs.reverse = true) (rf : separate hs.reverse = true)
    (same : graphOf g = graphOf h) (k : Nat) :
    SourceIntervalReadback.atFuel ⟨erase g,fs.reverse⟩ k = SourceIntervalReadback.atFuel ⟨erase h,hs.reverse⟩ k := by
  rw [finite_read closed left lf,finite_read closed right rf,same]

variable {K : Type} [DecidableEq K] {afterMeeting : RefState → Nat → Option K}

/-- Whole-observer agreement on all such physical prefixes, even before
    terminality, for every possible extension of the post-meeting semantics. -/
theorem agreement_before_meeting (closed : t.Closed) (run : Schedule.Trace Framed fs (init A t) raw)
    (sep : separate fs.reverse = true) (v : Term) :
    RetainedRoot.physical (graphOf raw) v ↔ (reference afterMeeting).denotes ⟨erase raw,fs.reverse⟩ v := by
  change RetainedRoot.atRoot (graphOf (erase raw)) _ _ ↔ RetainedRoot.atRoot (graphOf (erase raw)) _ _
  unfold RetainedRoot.atRoot
  cases Readback.graphRoot? (graphOf (erase raw)) with
  | some => exact Iff.rfl
  | none =>
    simp only [shared,sep,if_true]
    change (∃ k, GroupedKeyedObservation.atFuel (graphOf raw) k = some v) ↔
      ∃ k, SourceIntervalReadback.atFuel ⟨erase raw,fs.reverse⟩ k = some v
    simp only [finite_read closed run sep]

/-- The remaining physical readback obligation is restricted to blocked roots
    whose finite history actually contains a fan/fan meeting. -/
def AfterMeetingAgreement (o : Oracle) (keys : RefState → Nat → Option K) : Prop :=
  ∀ {A t fs raw}, t.Closed → CoupledPrefix o A t fs raw →
    Schedule.Terminal (RefStep o) ⟨erase raw,fs.reverse⟩ →
    separate fs.reverse = false → Readback.graphRoot? (graphOf (erase raw)) = none →
    ∃ name : K → GroupedStackOrder.Key, Function.Injective name ∧
      ∀ n, RootRequestAgreement.Queried (erase raw) n →
        GroupedStackOrder.keyAt raw n = (keys ⟨erase raw,fs.reverse⟩ n).map name

theorem agreement (post : AfterMeetingAgreement o afterMeeting) :
    GroupedRefinement.TerminalAgreement o RetainedRoot.physical (reference afterMeeting) := by
  rintro r g ⟨A,t,closed,fs,raw,rep,rfl,pre⟩ stop v
  have halted := (GroupedRequestMachine.terminal_erasure o fs.reverse g rep).mp stop
  rw [← rep]
  cases sep : separate fs.reverse with
  | true => exact agreement_before_meeting closed pre.physical sep v
  | false =>
    change RetainedRoot.atRoot (graphOf (erase raw)) _ _ ↔ RetainedRoot.atRoot (graphOf (erase raw)) _ _
    unfold RetainedRoot.atRoot
    cases result : Readback.graphRoot? (graphOf (erase raw)) with
    | some => exact Iff.rfl
    | none =>
      obtain ⟨name,inj,agree⟩ := post closed pre halted sep result
      simp only [shared,sep,Bool.false_eq_true,if_false]
      change (∃ k, GroupedKeyedObservation.atFuel (graphOf raw) k = some v) ↔ _
      simp only [GroupedKeyedObservation.representative raw (SoleFanTraceProjection.nodeIds pre.physical)]
      exact ⟨fun ⟨k,h⟩ => ⟨k,(RootRequestAgreement.read_eq raw _ name inj agree k [] _ _ (.pin 0)
          (fun _ => rfl)).trans h⟩,
        fun ⟨k,h⟩ => ⟨k,(RootRequestAgreement.read_eq raw _ name inj agree k [] _ _ (.pin 0)
          (fun _ => rfl)).symm.trans h⟩⟩

theorem meets_of_after_meeting (base : ReferenceAdequate meaning o (reference afterMeeting))
    (binding : GroupedRefinement.CorrectAtFans meaning o) (post : AfterMeetingAgreement o afterMeeting) :
    MeetsSpec meaning o implementation GroupedRefinement.interpretation RetainedRoot.physical
      (fun _ u => u) (reference afterMeeting) :=
  GroupedRefinement.meets_with_observation base binding (agreement post)

end S8S10.PortOrigin.IntervalRoot
