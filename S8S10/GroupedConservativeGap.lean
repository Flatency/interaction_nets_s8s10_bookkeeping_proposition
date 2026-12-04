import S8S10.GroupedConservativeWindows
import S8S10.BodyReportExtension

namespace S8S10.PortOrigin.GroupedConservativeGap

open GroupedConservativeAudit (seed g atStep frames raw first first_choice)
open GroupedSelfLive (src closed)
open SourceReportSchedules (reader Selects)
open ProducerBindingTransport (key)
open SourceTableSemantics (Fires Justifies)
open GroupedResidualReports (interpretation)
open FiniteSourceHistory (initial run)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

inductive WindowSite | left | right | nested | final_ deriving DecidableEq
def site : WindowSite → Nat × Nat × Nat
  | .left => (21,63,54)
  | .right => (22,62,55)
  | .nested => (38,80,93)
  | .final_ => (54,32,64)
def pair (z : WindowSite) := (key (atStep (site z).1) (site z).2.1 (site z).2.2).get (by cases z <;> decide +kernel)
def window (z : WindowSite) := (LampingBinderCut.window g (pair z)).get (by cases z <;> decide +kernel)

theorem window_choice (z : WindowSite) : Selects interpretation src g (pair z) d ↔ d = true := by
  have win : LampingBinderCut.window g (pair z) = some (window z) := (Option.some_get _).symm
  apply GroupedConservativeWindows.choice closed win
  · change ((window z).pins.commonCut src).isSome = true
    cases z <;> decide +kernel
  · change GroupedConservativeWindows.diagonal (window z) = true
    cases z <;> decide +kernel
  · apply Option.isNone_iff_eq_none.mp; cases z <;> decide +kernel
  · apply Option.isNone_iff_eq_none.mp; cases z <;> decide +kernel
  · cases z <;> decide +kernel

private def known (c : SourceHistoryJoin.Contact) :=
  let k := key c.state c.positive c.negative
  (k == some first && !c.answer) || ([WindowSite.left,.right,.nested].any (fun z => k == some (pair z)) && c.answer)

theorem legal : Schedule.Trace (Fires (reader interpretation) src) (frames 39) seed (atStep 39) := by
  apply SourceTableSemantics.realize (raw 39)
  have yes : (TraceSourceJoin.contacts [] (frames 39)).all known = true := by decide +kernel
  intro c mem
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil (raw 39) c mem
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp yes c mem) with one | later
  · obtain ⟨id,bit⟩ := Bool.and_eq_true_iff.mp one
    rw [SharedInputGraphSpec.named _ (beq_iff_eq.mp id),RefState.initialNet_of_steps pre]
    exact first_choice.mpr (by simpa using bit)
  · obtain ⟨any_,bit⟩ := Bool.and_eq_true_iff.mp later
    obtain ⟨z,_,id⟩ := List.any_eq_true.mp any_
    rw [SharedInputGraphSpec.named _ (beq_iff_eq.mp id),RefState.initialNet_of_steps pre]
    exact (window_choice z).mpr bit

def stepNo (b : Bool) := if b then 40 else 39
def pos (b : Bool) := if b then 88 else 84
def neg (b : Bool) := if b then 101 else 97
def missing (b : Bool) := (key (atStep (stepNo b)) (pos b) (neg b)).get (by cases b <;> decide +kernel)
def sockets (b : Bool) := (GroupedLambdaSockets.fromKey g (missing b)).get (by cases b <;> decide +kernel)

theorem no_row (b : Bool) (ran : run (initial src) ps = some s) :
    GroupedLambdaSockets.locate src s (sockets b) false = none := by
  let accept := fun v => (GroupedLambdaSockets.locate src v (sockets b) false).isNone
  have all_ : FiniteSourceHistory.check accept 9 (initial src) = true := by cases b <;> decide +kernel
  exact Option.isNone_iff_eq_none.mp (FiniteSourceHistory.check_sound all_ (FiniteSourceHistory.reach_of_run ran))

/-- All scripts are excluded, including those on which the two grouped
    rows would have been sampled at different prefixes. -/
theorem no_report (b : Bool) : ¬ GroupedResidualReports.raw src g (missing b) ps w := by
  rintro (((old | copy) | local_) | later)
  · have noRet : MultiOwnerBodyReturn.fromKey src g (missing b) = none :=
      Option.isNone_iff_eq_none.mp (by cases b <;> decide +kernel)
    change BinderReturnReference.reports src g (missing b) ps w at old
    rw [BinderReturnReference.no_return closed (by simp [MultiOwnerBodyReturn.decode,noRet])
      (by simp [IdentityCallerWindow.decode,IdentityCallerWindow.ticket,noRet])] at old
    rcases old with (direct | tree) | grouped
    · apply BinderSubtreeReference.absent _ direct
      apply Option.isNone_iff_eq_none.mp; cases b <;> decide +kernel
    · obtain ⟨_,dec,_⟩ := (InputGraphSocketBindings.reports_iff closed).mp tree
      have off : (InputGraphSocketBindings.exposure src g (missing b)).isNone := by cases b <;> decide +kernel
      simp [dec] at off
    · obtain ⟨k,_,_,found,_,seen,_⟩ := (GroupedSocketLamping.reports_iff closed).mp grouped
      have eq : GroupedLambdaSockets.fromKey g (missing b) = some (sockets b) := (Option.some_get _).symm
      cases Option.some.inj (found.symm.trans eq)
      obtain ⟨_,_,_,_,_,ran,loc,_⟩ := seen false
      simp [no_row b ran] at loc
  · have pin := (CopiedPinSeparation.pins_defined copy false false).1
    have off : (DynamicCopySockets.pin g (missing b).1 false).isSome = false := by cases b <;> decide +kernel
    simp [off] at pin
  · obtain ⟨_,_,_,_,found,_⟩ := local_
    have off : (LampingBinderCut.window g (missing b)).isNone := by cases b <;> decide +kernel
    simp [found] at off
  · obtain ⟨_,_,found,_⟩ := later
    have off : (GroupedResidualPins.decode g (missing b)).isNone := by cases b <;> decide +kernel
    simp [found] at off

theorem source_gap (b d : Bool) : ¬ Selects interpretation src g (missing b) d := by
  rintro ⟨_,_,rd,_⟩
  exact no_report b rd.1

theorem body_legal : Schedule.Trace (Fires (reader BodyReportExtension.meaning) src)
    (frames 39) seed (atStep 39) := BodyReportExtension.trace closed legal

theorem body_no_report (b : Bool) : ¬ BodyReportExtension.meaning src g (missing b) ps w := by
  have off : EagerBodyPins.decode g (missing b) = none := Option.isNone_iff_eq_none.mp (by cases b <;> decide +kernel)
  intro rd
  exact no_report b ((BodyReportExtension.confirmed_at_none off).mp rd).1

theorem body_gap (b d : Bool) : ¬ Justifies (reader BodyReportExtension.meaning) src
    (atStep (stepNo b)) (pos b) (neg b) d := by
  have named : key (atStep (stepNo b)) (pos b) (neg b) = some (missing b) := (Option.some_get _).symm
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps (raw _).steps]
  rintro ⟨_,_,rd,_⟩
  exact body_no_report b rd

theorem same_state (b : Bool) : key (atStep 39) (pos b) (neg b) = some (missing b) := by cases b <;> decide +kernel

theorem both_live (b : Bool) : HistoryOracle.LiveFan (atStep 39) (pos b) (neg b) := by cases b <;> decide +kernel

theorem live : HistoryOracle.LiveFan (atStep 39) 84 97 := both_live false

theorem both_missing (b d : Bool) : ¬ Justifies (reader BodyReportExtension.meaning) src (atStep 39) (pos b) (neg b) d := by
  rw [SharedInputGraphSpec.named _ (same_state b),RefState.initialNet_of_steps (raw 39).steps]
  rintro ⟨_,_,rd,_⟩
  exact body_no_report b rd

theorem not_covered : ¬ SourceDecisionView.Covered (reader BodyReportExtension.meaning) ReachableSourceReference.closedInputs := by
  intro coverage
  let site : SourceDecisionView.Site (reader BodyReportExtension.meaning) ReachableSourceReference.closedInputs :=
    ⟨allLAPP,src,closed,frames 39,atStep 39,84,97,body_legal,live⟩
  obtain ⟨d,h⟩ := coverage site
  exact both_missing false d h

end S8S10.PortOrigin.GroupedConservativeGap
