import S8S10.ReturnPortAgreement
import S8S10.GroupedSocketSingleton
import S8S10.SocketRowExposures
import S8S10.AffineReturnSites

namespace S8S10.PortOrigin.BinderReferenceCalls

open BinderReturnReference (reports)
open BinaryCopyExamples (openKey repKey)
open SourceReportSchedules (reader Selects)
open SourceTableSemantics (Justifies)
open ProducerBindingTransport (key)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

abbrev rows := SocketRowHistory.reports SocketRowHistory.At

private theorem closed_ : Source.openSource.Closed :=
  (no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)

theorem open_rows : reports Source.openSource Trace.openStart.net openKey xs w ↔
    rows Source.openSource Trace.openStart.net openKey xs w := by
  apply (BinderReturnReference.no_return closed_ (Option.isNone_iff_eq_none.mp (by decide +kernel))
    (Option.isNone_iff_eq_none.mp (by decide +kernel))).trans
  let group := GroupedLambdaSockets.fromKey Trace.openStart.net openKey
  have hit : group.isSome := by decide +kernel
  exact (BinderSubtreeReference.group_reports closed_ ((Option.some_get hit).symm) (Option.isNone_iff_eq_none.mp (by decide +kernel))).trans
    GroupedSocketSingleton.open_reports

theorem repeated_rows (c : Bool) : reports RepeatedSource.source RepeatedTrace.initial.net (repKey c) xs w ↔
    rows RepeatedSource.source RepeatedTrace.initial.net (repKey c) xs w := by
  apply (BinderReturnReference.no_return RepeatedCoverageFrontier.closed (Option.isNone_iff_eq_none.mp (by cases c <;> decide +kernel))
    (Option.isNone_iff_eq_none.mp (by cases c <;> decide +kernel))).trans
  let group := GroupedLambdaSockets.fromKey RepeatedTrace.initial.net (repKey c)
  have hit : group.isSome := by cases c <;> decide +kernel
  exact (BinderSubtreeReference.group_reports RepeatedCoverageFrontier.closed ((Option.some_get hit).symm)
    (Option.isNone_iff_eq_none.mp (by cases c <;> decide +kernel))).trans (GroupedSocketSingleton.repeated_reports c)

private theorem transport {t : Term} {r : RefState} (id : key r p n = some k) (base : r.initialNet = g)
    (all : ∀ {xs w}, reports t g k xs w ↔ rows t g k xs w) :
    Justifies (reader reports) t r p n d ↔ Justifies (reader rows) t r p n d := by
  rw [SharedInputGraphSpec.named _ id,SharedInputGraphSpec.named _ id,base]
  simp only [Selects,all]

theorem open_first (pre : Schedule.Steps (RefStep o) nSteps Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) : Justifies (reader reports) Source.openSource r p n d ↔ d = false := by
  obtain ⟨_,base,_,⟨_,id,canonical⟩,_,_⟩ := OpenSourceTable.first_read pre first live OpenLocalHistory.orders_expose.1
  have name : key r p n = some openKey := id.trans (canonical.symm.trans (Option.some_get _).symm)
  exact (transport name base open_rows).trans (SocketRowExposures.open_first pre first live)

theorem repeated_site (c : Bool) (pre : Schedule.Steps (RefStep o) nSteps RepeatedTrace.initial r)
    (named : RepeatedAllScheduleContacts.classify r p n = some (if c then 4 else 5)) :
    Justifies (reader reports) RepeatedSource.source r p n d ↔ d = true := by
  have id : key r p n = some (repKey c) := (RepeatedAllScheduleContacts.classify_iff (i := if c then 4 else 5)).mp named
  exact (transport id (RefState.initialNet_of_steps pre) (repeated_rows c)).trans (SocketRowExposures.repeated_site c pre named)

namespace Returns
open IdentityCallerSites (term named site closed)

theorem exact_rows (i : Bool) : reports term site.initialNet (named i) xs w ↔
    BinderReturnReference.sourceReturns term site.initialNet (named i) xs w := by
  apply ReturnPortAgreement.only_return (f := IdentityCallerSites.raw i) closed (Option.some_get _).symm
  apply Option.isNone_iff_eq_none.mp
  cases i <;> decide +kernel

/-- Even the actual 17-step, fan/fan-free prefix reaches two waiting
    pairs at which all the earlier binder, subtree and group reports miss. -/
theorem missing (i : Bool) : ¬ BinderSubtreeReference.reports term site.initialNet (named i) xs w := by
  have off := ReturnPortAgreement.excludes (t := term) (g := site.initialNet) (k := named i)
    (f := IdentityCallerSites.raw i) (Option.some_get _).symm
  rintro ((n|tr)|row)
  · exact BinderSubtreeReference.absent off.1 n
  · obtain ⟨e,hit,_⟩ := (InputGraphSocketBindings.reports_iff closed).mp tr
    have no : (InputGraphSocketBindings.exposure term site.initialNet (named i)).isNone := by cases i <;> decide +kernel
    simp [hit] at no
  · obtain ⟨p,_,_,hit,_⟩ := row
    simp [off.2] at hit

theorem waiting : Schedule.Trace (SourceTableSemantics.Fires (reader reports) term) IdentityCallerSites.prefix_.1 IdentityCallerSites.seed site ∧
    IdentityCallerSites.prefix_.1.length = 17 ∧ TraceSourceJoin.contacts [] IdentityCallerSites.prefix_.1 = [] ∧
    ∀ i, HistoryOracle.LiveFan site (IdentityCallerSites.pos i) (IdentityCallerSites.neg i) ∧
      ∀ d, Justifies (reader reports) term site (IdentityCallerSites.pos i) (IdentityCallerSites.neg i) d ↔ d = true := by
  obtain ⟨tr,len,none_,live⟩ := IdentityCallerSites.native (reader reports)
  refine ⟨tr,len,none_,fun i => ⟨live i,fun d => ?_⟩⟩
  have id := IdentityCallerSites.name i
  rw [SharedInputGraphSpec.named _ id]
  have old := (SharedInputGraphSpec.named _ id).mp ((CombinedBodyReturn.site_choice (d := true) id rfl).mpr rfl)
  have input := ReachableSourceReference.source_on_trace (r := IdentityCallerSites.seed)
    (Readback.graphInput_compile (fun _ => true) closed) tr
  exact ReturnPortAgreement.return_choice closed input (exact_rows i) ((SharedInputGraphSpec.selects_add ..).mpr (Or.inl old))

end Returns

namespace Affine
open AffineReturnSites (term site closed named)

theorem rows_iff (i : Bool) : reports term site.initialNet (named i) xs w ↔
    BinderReturnReference.sourceReturns term site.initialNet (named i) xs w := by
  apply ReturnPortAgreement.only_return closed (AffineReturnSites.recognized i)
  apply Option.isNone_iff_eq_none.mp
  cases i <;> decide +kernel

theorem waiting : Schedule.Trace (SourceTableSemantics.Fires (reader reports) term) AffineReturnSites.prefix_.1 AffineReturnSites.seed site ∧
    AffineReturnSites.prefix_.1.length = 16 ∧ TraceSourceJoin.contacts [] AffineReturnSites.prefix_.1 = [] ∧
    ∀ i, HistoryOracle.LiveFan site (AffineReturnSites.pos i) (AffineReturnSites.neg i) ∧
      ∀ d, Justifies (reader reports) term site (AffineReturnSites.pos i) (AffineReturnSites.neg i) d ↔ d = true := by
  obtain ⟨tr,len,none_,live⟩ := AffineReturnSites.native (reader reports)
  refine ⟨tr,len,none_,fun i => ⟨live i,fun d => ?_⟩⟩
  have id := AffineReturnSites.name i
  rw [SharedInputGraphSpec.named _ id]
  have old := (SharedInputGraphSpec.named _ id).mp ((AffineReturnSites.choice (d := true) i).mpr rfl)
  have input := ReachableSourceReference.source_on_trace (r := AffineReturnSites.seed)
    (Readback.graphInput_compile (fun _ => true) closed) tr
  exact ReturnPortAgreement.return_choice closed input (rows_iff i) ((SharedInputGraphSpec.selects_add ..).mpr (Or.inr old))

end Affine
end S8S10.PortOrigin.BinderReferenceCalls
