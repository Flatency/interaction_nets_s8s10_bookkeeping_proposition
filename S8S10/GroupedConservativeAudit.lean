import S8S10.GroupedResidualRegression
import S8S10.GroupedSelfLive

namespace S8S10.PortOrigin.GroupedConservativeAudit

open GroupedSelfLive (src closed nf)
open SourceReportSchedules (reader Selects)
open ProducerBindingTransport (key Key)
open SourceTableSemantics (Fires Justifies)
open GroupedResidualReports (interpretation)
open FrontCopyFanHistory (compareRequests)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

abbrev seed := refInit allLAPP src
abbrev g := compileRoot allLAPP src
def atStep (n : Nat) := Nat.repeat (ReferenceDriver.tick compareRequests) n seed
abbrev frames (n : Nat) := (atStep n).past.reverse

theorem raw (n : Nat) : Schedule.Trace (RefFire compareRequests) (frames n) seed (atStep n) := by
  obtain ⟨_,steps⟩ := ReferenceDriver.repeat_prefix compareRequests n seed
  obtain ⟨fs,path,_⟩ := steps.labels
  change Schedule.Trace (RefFire compareRequests) fs seed (atStep n) at path
  rw [show frames n = fs by simp [frames,FixedReference.past_of_trace path,seed,refInit]]
  exact path

def first := (key (atStep 20) 50 11).get (by decide +kernel)
theorem named : key (atStep 20) 50 11 = some first := (Option.some_get _).symm

/-- Contracting the root beta redex exposes the native birth. -/
theorem root_birth : BinderPortExposure.Exposed src g first [[]] :=
  (BinderAndSubtreeReports.check_iff (pre := []) (cut := []) closed).mp (by decide +kernel)

theorem first_comm : Selects interpretation src g first false := by
  have old : Selects BinderAndSubtreeReports.reports src g first false :=
    (BinderAndSubtreeReports.choices closed).mpr (.inl ⟨⟨_,root_birth⟩,by decide +kernel⟩)
  obtain ⟨ps,w,rd,pick⟩ := (BinderSubtreeReference.known_iff closed (by decide +kernel)).mpr old
  exact PositiveReportSupport.comm_iff.mpr ⟨ps,w,.inl (.inl (.inl (.inl rd))),pick⟩

theorem first_choice : Selects interpretation src g first d ↔ d = false :=
  ⟨fun hit => PositiveReportSupport.consistent _ hit first_comm,fun h => h ▸ first_comm⟩

theorem first_at : Justifies (reader interpretation) src (atStep 20) 50 11 d ↔ d = false := by
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps (raw 20).steps]
  exact first_choice

/-- The first twenty-one native frames, including the first fan, have a
    source justification under the confirmed report reader. -/
theorem first_prefix : Schedule.Trace (Fires (reader interpretation) src) (frames 21) seed (atStep 21) := by
  apply SourceTableSemantics.realize (raw 21)
  let ok := fun (c : SourceHistoryJoin.Contact) => (key c.state c.positive c.negative == some first) && !c.answer
  have all_ : (TraceSourceJoin.contacts [] (frames 21)).all ok = true := by decide +kernel
  intro c mem
  obtain ⟨id,bit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_ c mem)
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil (raw 21) c mem
  rw [SharedInputGraphSpec.named _ (beq_iff_eq.mp id),RefState.initialNet_of_steps pre]
  exact first_choice.mpr (by simpa using bit)

end S8S10.PortOrigin.GroupedConservativeAudit
