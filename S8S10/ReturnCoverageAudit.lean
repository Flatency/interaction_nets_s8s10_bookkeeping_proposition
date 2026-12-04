import S8S10.ReturnCutCompatibility
import S8S10.OmegaEagerReaderGap

namespace S8S10.PortOrigin.ReturnCoverageAudit

open BinderReturnReference (reports)
open SourceReportSchedules (reader)
open SourceTableSemantics (Fires Justifies)
open ReferenceExamples (omega)
open OmegaEagerReaderGap (seed endpoint frames)
open ProducerBindingTransport (key)
open ReachableSourceReference (closedInputs)

private theorem closed : omega.Closed := by
  simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

/-- Each earlier commitment has independent positive source evidence on
    the full reader, evaluated at the graph before that interaction. -/
private def witnessed (c : SourceHistoryJoin.Contact) :=
  (key c.state c.positive c.negative).any fun k =>
    let g := c.state.initialNet
    BinderSubtreeReference.known omega g k &&
      BinderAndSubtreeReports.audit omega g k [([],[]),([[]],[]),([[],[]],[])] c.answer

theorem prefix_ : Schedule.Trace (Fires (reader reports) omega) frames seed endpoint := by
  apply SourceTableSemantics.realize OmegaEagerReaderGap.native
  have tested : (TraceSourceJoin.contacts [] frames).all witnessed = true := by decide +kernel
  intro c inside
  obtain ⟨k,named,pass⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp tested c inside)
  obtain ⟨known,yes⟩ := Bool.and_eq_true_iff.mp pass
  apply (SharedInputGraphSpec.named _ named).mpr
  apply (SharedInputGraphSpec.selects_add ..).mpr
  exact .inl ((BinderSubtreeReference.known_iff closed known).mpr ((BinderAndSubtreeReports.audited closed yes).mpr rfl))

def missing (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) :=
  (MultiOwnerBodyReturn.fromKey t g k).isNone && (NativeBinderSocketRead.decode t g k).isNone &&
    (GroupedLambdaSockets.fromKey g k).isNone && (InputGraphSocketBindings.exposure t g k).isNone

/-- A missing native shape rules out all source scripts in the union,
    including any report that would have undecided rows. -/
theorem missing_no_report (ct : t.Closed) (miss : missing t g k = true) :
    ¬ reports t g k xs w := by
  simp only [missing,Bool.and_eq_true_iff,Option.isNone_iff_eq_none] at miss
  obtain ⟨⟨⟨ret,native⟩,group⟩,tree⟩ := miss
  rw [BinderReturnReference.no_return ct (by simp [MultiOwnerBodyReturn.decode,ret])
    (by simp [IdentityCallerWindow.decode,IdentityCallerWindow.ticket,ret])]
  rintro ((sock|graph)|rows)
  · exact BinderSubtreeReference.absent native sock
  · obtain ⟨e,found,_⟩ := (InputGraphSocketBindings.reports_iff ct).mp graph
    simp [tree] at found
  · obtain ⟨s,_,_,found,_⟩ := rows
    simp [group] at found

def producer := (key endpoint 25 28).get (by decide +kernel)

private def copied (right : Bool) (p : Source.Addr) : GroupedRequestOrigins.History :=
  .copy (.source [.fn]) [[.fn,.body,if right then .arg else .fn]] (.source p)

private def request (right : Bool) : GroupedRequestOrigins.Request :=
  ⟨copied right [.arg],[.arg,.body,.arg],⟨[[.arg,.body,.fn]],[[.arg,.body,.arg]]⟩⟩

/-- The producer names exist. A copied splitter's second arm meets the
    copied application's operand. The same moving request crosses both. -/
theorem producer_shapes :
    FrozenSocketOrigins.locate endpoint.initialNet producer.1 =
      some (.front (.splitter (request true)) 1 (request false)) ∧
    FrozenSocketOrigins.locate endpoint.initialNet producer.2 =
      some (.front (.node .app (copied true [.arg,.body])) 0 (request false)) := by
  exact ⟨rfl,rfl⟩

theorem no_report (xs w) : ¬ reader reports omega endpoint 25 28 xs w := by
  rintro ⟨k,named,report⟩
  have atKey : key endpoint 25 28 = some producer := (Option.some_get _).symm
  cases Option.some.inj (atKey.symm.trans named)
  exact missing_no_report closed (by decide +kernel) report

theorem waiting : frames.length = 11 ∧
    (TraceSourceJoin.contacts [] frames).map (·.answer) = [false,true,true,false] ∧
    Schedule.Trace (Fires (reader reports) omega) frames seed endpoint ∧
    HistoryOracle.LiveFan endpoint 25 28 ∧ ∀ d, ¬ Justifies (reader reports) omega endpoint 25 28 d := by
  refine ⟨OmegaEagerReaderGap.strict_prefix.1,OmegaEagerReaderGap.strict_prefix.2.1,prefix_,
    OmegaEagerReaderGap.second_gap.1,?_⟩
  rintro d ⟨xs,w,h,_⟩
  exact no_report xs w h

/-- This exact report union fails coverage for all closed inputs. -/
theorem not_covered : ¬ SourceDecisionView.Covered (reader reports) closedInputs := by
  intro all
  let s : SourceDecisionView.Site (reader reports) closedInputs :=
    ⟨_,omega,closed,frames,endpoint,25,28,prefix_,waiting.2.2.2.1⟩
  obtain ⟨d,admitted⟩ := all s
  exact waiting.2.2.2.2 d admitted

/-- Consequently no total oracle realizes exactly the schedules of this
    particular report union on all closed compilations. -/
theorem no_total_oracle (o : Oracle) : ¬ ReachableSourceReference.Represents (reader reports) closedInputs o := by
  intro rep
  exact not_covered (fun s => ⟨_,(ReachableSourceReference.represents_iff.mp rep s _).mpr rfl⟩)

end S8S10.PortOrigin.ReturnCoverageAudit
