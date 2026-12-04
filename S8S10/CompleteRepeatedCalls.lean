import S8S10.CompleteLineageObservation
import S8S10.RepeatedLampingFamily
import S8S10.RepeatedRecognitionWitness
import S8S10.RepeatedPortDescendants
import S8S10.GeneralPortRegression
import S8S10.IdentitySyntaxLocations

namespace S8S10.PortOrigin.CompleteRepeatedCalls

open CompleteMeetingKeys (Key key vertex)
open RepeatedSource (source)
open RepeatedTrace (initial)
open RepeatedMeetings (endpoint pos neg expected)
open RepeatedEveryPrefix (sourceInput)
open Schedule (Steps)
open CompleteLineageObservation (evaluate initialLabel)

/-- For a fixed compiled input, complete names carry all the information used
    by the actual side and branch lookup at an auxiliary port. The birth label
    and the native resident tag are both reconstructed for each prefix. -/
theorem port_of_same_vertex (ct : t.Closed) (left : Steps (RefStep o) k (refInit A t) r)
    (right : Steps (RefStep o') h (refInit A t) s) (lp : vertex t r p tag = some tree)
    (rp : vertex t s n tag = some tree) (b : Bool) :
    Lineage.atPort (CompleteLineageObservation.input A t) ⟨r⟩ p b =
      Lineage.atPort (CompleteLineageObservation.input A t) ⟨s⟩ n b := by
  let I := CompleteLineageObservation.input A t
  let B := SourcePlacementRecovery.fromGraph (compileRoot A t)
  let interp := initialLabel B t I
  have same : CompleteLineageObservation.SeedAgrees I (CompiledSiteNames.seed B t) interp := by
    intro i tag name _ found
    simp [interp,initialLabel,CompiledSiteNames.seed_resolves found]
  have readAt {o h u id} (pre : Steps (RefStep o) h (refInit A t) u) (id_ : vertex t u id tag = some tree) :
      (Lineage.history I u.past).lookup id = evaluate interp tree ∧ u.net.nodes.lookup id = some tag := by
    have member := (CompleteMeetingKeys.resident ct pre).mpr ⟨_,id_⟩
    have original := RefState.initialNet_of_steps pre
    simp only [vertex,SourcePlacementRecovery.placement,original] at id_
    exact ⟨CompleteLineageObservation.label same pre member id_,
      IdentitySyntaxLocations.lookup_of_mem (ReachableNodeIds.of_wellFormed (reference_compiled_wellFormed ct pre)) member⟩
  obtain ⟨labelP,tagP⟩ := readAt left lp
  obtain ⟨labelN,tagN⟩ := readAt right rp
  change Lineage.atPort I _ _ _ = Lineage.atPort I _ _ _
  simp only [Lineage.atPort,labelP,labelN,tagP,tagN]

set_option maxRecDepth 90000
set_option maxHeartbeats 4500000

def name (i : Bool) : Key :=
  (key source (endpoint false).ref (pos false i) (neg false i)).get (by cases i <;> decide +kernel)

/-- The two concrete schedules allocate their native cells in opposite orders. -/
theorem examples (alt i : Bool) : key source (endpoint alt).ref (pos alt i) (neg alt i) = some (name i) := by
  cases alt <;> cases i <;> decide +kernel

theorem name_injective : Function.Injective name := by
  intro i j eq
  cases i <;> cases j <;> first | rfl | exact (by decide +kernel : name _ ≠ name _) eq | contradiction

/-- A membership test on the two complete producers. The decided patch and
    the source contents of the auxiliaries play no role in this test. -/
def Named (r : RefState) (p n : Nat) (c : Bool) := key source r p n = some (name c)

theorem ports (pre : Steps (RefStep o) k initial r) (named : Named r p n c) (b : Bool) :
    Lineage.atPort sourceInput ⟨r⟩ p b = some (expected .binder c b) ∧
    Lineage.atPort sourceInput ⟨r⟩ n b = some (expected .body c b) := by
  obtain ⟨rp,rn⟩ := CompleteMeetingKeys.key_iff.mp named
  obtain ⟨sp,sn⟩ := CompleteMeetingKeys.key_iff.mp (examples false c)
  have left := port_of_same_vertex RepeatedCoverageFrontier.closed pre (RepeatedMeetings.reachable false) rp sp b
  have right := port_of_same_vertex RepeatedCoverageFrontier.closed pre (RepeatedMeetings.reachable false) rn sn b
  have here := RepeatedMeetings.ports false c b
  have clearP := Lineage.atPort_change_rows RepeatedMeetings.input [] (endpoint false) (pos false c) b
  have clearN := Lineage.atPort_change_rows RepeatedMeetings.input [] (endpoint false) (neg false c) b
  exact ⟨left.trans (clearP.trans here.1),right.trans (clearN.trans here.2)⟩

theorem cells (pre : Steps (RefStep o) k initial r) (named : Named r p n c)
    (observed : RepeatedHistoryMeeting.Seen moves c part) (i j : Bool) :
    RepeatedHistoryMeeting.probe part r p n i j =
      some (if i == j then [(RepeatedLocalHistory.occurrence j,RepeatedLocalHistory.binder i)] else []) := by
  simp only [RepeatedHistoryMeeting.probe,(ports pre named i).1,(ports pre named j).2]
  exact RepeatedHistoryMeeting.observed_wires observed i j

theorem changes_of_order (l : Steps (RefStep o) k initial r) (p1 : Named r p n c)
    (r' : Steps (RefStep o') h initial s) (p2 : Named s u v c)
    (xs : RepeatedHistoryMeeting.Seen left c a) (ys : RepeatedHistoryMeeting.Seen right c b) :
    RepeatedHistoryMeeting.probe a r p n = RepeatedHistoryMeeting.probe b s u v := by
  funext i j
  exact (cells l p1 xs i j).trans (cells r' p2 ys i j).symm

theorem choice (pre : Steps (RefStep o) k initial r) (named : Named r p n c)
    (observed : RepeatedHistoryMeeting.Seen moves c part) (d : Bool) :
    PreservesBinding (RepeatedHistoryMeeting.binding part r p n) d ↔ d = true := by
  have diag (i j : Bool) : RepeatedHistoryMeeting.binding part r p n i j ↔ i = j := by
    unfold RepeatedHistoryMeeting.binding
    rw [cells pre named observed]
    cases i <;> cases j <;> decide
  cases d
  · constructor
    · intro h
      exact (diag false true).mp ((h false true).mp (by decide))
    · intro e; contradiction
  · simp [PreservesBinding,Patch.supports_ann,diag]

private theorem same_ports (pre : Steps (RefStep o) k initial r) (site : Named r p n c) (b : Bool) :
    Lineage.atPort sourceInput ⟨r⟩ p b = Lineage.atPort sourceInput ⟨(endpoint false).ref⟩ (pos false c) b ∧
    Lineage.atPort sourceInput ⟨r⟩ n b = Lineage.atPort sourceInput ⟨(endpoint false).ref⟩ (neg false c) b :=
  ⟨(ports pre site b).1.trans (ports (RepeatedMeetings.reachable false) (examples false c) b).1.symm,
   (ports pre site b).2.trans (ports (RepeatedMeetings.reachable false) (examples false c) b).2.symm⟩

/-- After further arbitrary source contractions (possibly erasing copies),
    these are precisely the surviving lexical bindings. A binder from the
    other dynamic call is rejected even when both branch bits match. -/
theorem surviving (lr : Steps (RefStep o) k initial r) (l : Named r p n c)
    (rr : Steps (RefStep o') h initial s) (right : Named s p' n' d)
    (prefixRun : FiniteSourceHistory.run RepeatedSource.initial beforeScript = some before)
    (atCut : RepeatedRecognition.sourceKey before cut = some (RepeatedRecognition.callKey d))
    (step : FiniteSourceHistory.step before cut = some u) (after : FiniteSourceHistory.run u tail = some v)
    (i j : Bool) :
    ∃ rows, RepeatedPortDescendants.read u tail r s p n' i j = some rows ∧ ∀ a b,
      (a,b) ∈ rows ↔ Source.binderAt v.erase a = some b ∧
        CheckpointPortDescendants.ancestor u tail a = some (RepeatedPortDescendants.leaf d j) ∧ c = d ∧ i = j := by
  obtain ⟨rows,got,exact_⟩ := RepeatedPortDescendants.physical
    (RepeatedMeetings.reachable false) (RepeatedRecognition.original_exposes false c)
    (RepeatedMeetings.reachable false) (RepeatedRecognition.original_exposes false d) prefixRun atCut step after i j
  exact ⟨rows,by simpa only [RepeatedPortDescendants.read,(same_ports lr l i).1,(same_ports rr right j).2] using got,exact_⟩

/-- One actual Flatency beta for this two-member family suffices for all
    the independently named, dynamically distinct native ports. -/
theorem lamping :
    ∃ a b, LampingProjection.FamilyAccess (LampingProjection.encode source)
      (LampingProjection.encode RepeatedSource.afterOuter.erase) (LampingProjection.encode RepeatedLampingFamily.developed.erase)
      [RepeatedLampingFamily.cut false,RepeatedLampingFamily.cut true] a b ∧
      ∀ {o k r p n c o' h s u v d}, Steps (RefStep o) k initial r → Named r p n c →
        Steps (RefStep o') h initial s → Named s u v d → ∀ i j,
        RepeatedLampingFamily.PinBinds b r p s v i j ↔ c = d ∧ i = j := by
  obtain ⟨a,b,stage,all_⟩ := RepeatedLampingFamily.two_calls
  refine ⟨a,b,stage,?_⟩
  intro o k r p n c o' h s u v d left l right rr i j
  have ref_ := (all_ (RepeatedMeetings.reachable false) (RepeatedRecognition.original_exposes false c)
    (RepeatedMeetings.reachable false) (RepeatedRecognition.original_exposes false d)).2.2 i j
  simpa only [RepeatedLampingFamily.PinBinds,RepeatedLampingFamily.pinAddress,(same_ports left l i).1,
    (same_ports right rr j).2] using ref_

theorem sockets (c : Bool) :
    CompleteMeetingKeys.oldKey (SourcePlacementRecovery.fromGraph initial.net) source initial.net (name c) =
      some (BinaryCopyExamples.repKey c) := by cases c <;> decide +kernel

/-- At these actual complete names the general source-report reader, as
    well as direct preservation of the four bindings, selects exactly ANN. -/
theorem reference_choice (pre : Steps (RefStep o) k initial r) (named : Named r p n c) (d : Bool) :
    SourceTableSemantics.Justifies (CompleteKeyReference.reader (CompleteKeyReference.lift GeneralPortReference.meaning))
        source r p n d ↔ d = true := by
  have seed : r.initialNet = initial.net := RefState.initialNet_of_steps pre
  rw [CompleteKeyDecisions.at_key named,seed]
  simpa only [CompleteKeyDecisions.Selects,CompleteKeyReference.lift,sockets,Option.some.injEq,exists_eq_left',
    SourceReportSchedules.Selects] using (GeneralPortRegression.repeated_choice (d := d) c)

/-- The row-block observer also accepts histories where the shared inner
    redex contracts before its surrounding function is duplicated. Here the
    two rows may be found at different prefixes. Recorded marks may vary;
    the relative position of the owned variable and its branch do not. -/
theorem socket_history (pre : Steps (RefStep o) k initial r) (named : Named r p n c) :
    (∃ w, CompleteKeyReference.reader (CompleteKeyReference.lift ConfirmedCallReports.reports)
        source r p n xs w) ↔ BinaryCopyExamples.Exposed source (BinaryCopyExamples.repTickets c) xs := by
  have seed : r.initialNet = initial.net := RefState.initialNet_of_steps pre
  change key source r p n = some (name c) at named
  simp only [CompleteKeyReference.reader,CompleteKeyReference.lift,named,seed,sockets,Option.some.injEq,
    exists_eq_left',ConfirmedCallReports.repeated_rows]
  exact BinaryCopyExamples.exists_iff (BinaryCopyExamples.repeated_cert c) (BinaryCopyExamples.repeated_native c)

theorem socket_paths (pre : Steps (RefStep o) k initial r) (named : Named r p n c)
    (hit : CompleteKeyReference.reader (CompleteKeyReference.lift ConfirmedCallReports.reports) source r p n xs w) :
    ∃ a : Bool → LambdaSocketRows.Answer, w = LambdaSocketRows.cells a ∧
      (∀ i, SocketRowHistory.At source (BinaryCopyExamples.repTickets c) xs i (a i)) ∧
      ∀ i j, (LambdaSocketRows.paths (a i)).get j = if i = j then [[Branch.body]] else [] := by
  have seed : r.initialNet = initial.net := RefState.initialNet_of_steps pre
  change key source r p n = some (name c) at named
  simp only [CompleteKeyReference.reader,CompleteKeyReference.lift,named,seed,sockets,Option.some.injEq,
    exists_eq_left',ConfirmedCallReports.repeated_rows] at hit
  obtain ⟨q,a,_,same,_,at_,rows⟩ := hit
  cases Option.some.inj (same.symm.trans (BinaryCopyExamples.repeated_native c))
  refine ⟨a,rows,at_,?_⟩
  intro i j
  rw [BinaryCopyExamples.geometry (BinaryCopyExamples.repeated_cert c) (at_ i)]
  cases i <;> cases j <;> rfl

/-- Two distinct source orders that expose these rows need not agree on the
    chronological copy words. One of them copies the already reduced result. -/
theorem source_orders (pre : Steps (RefStep o) k initial r) (named : Named r p n c) (early : Bool) :
    ∃ w, CompleteKeyReference.reader (CompleteKeyReference.lift ConfirmedCallReports.reports) source r p n
      (SocketRowExposures.order early) w := by
  apply (socket_history pre named).mpr
  exact (BinaryCopyExamples.exists_iff (BinaryCopyExamples.repeated_cert c) (BinaryCopyExamples.repeated_native c)).mp
    (SocketRowExposures.repeated_reports early c)

end S8S10.PortOrigin.CompleteRepeatedCalls
