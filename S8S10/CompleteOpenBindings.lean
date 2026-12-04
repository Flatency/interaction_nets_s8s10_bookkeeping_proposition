import S8S10.CompleteKeyTraceExample
import S8S10.OneTraceReference

namespace S8S10.PortOrigin.CompleteOpenBindings

open Schedule (Trace Steps MaximalRun Unlabelled)
open CompleteKeyTraceExample (report consistent)
open CompleteKeyTraceExample.OpenBinding (firstName)
open CompleteKeyReference (reader)
open CompleteKeySpecification (Halt)
open Source (openSource Addr)
open PortOrigin.Trace (openStart openMeet)
open BinaryCopyExamples (openTickets openKey openExpect)
open SourceTableSemantics (Fires Justifies)
open OpenTerminalChoice (intended captured)

private theorem ancestry_name : CompleteMeetingKeys.oldKey (SourcePlacementRecovery.fromGraph openStart.net)
    openSource openStart.net firstName = some openKey := by
  have base := RefState.initialNet_of_steps (PortOrigin.Trace.open_reachable (fun _ _ _ => false))
  have extracted := CompleteMeetingKeys.old_key_eq CompleteKeyTraceExample.OpenBinding.named
  simp only [SourcePlacementRecovery.placement,base] at extracted
  exact extracted.symm.trans (Option.some_get _).symm

/-- An exposed finite source history supplies each row in its own lexical
    window. The input identity uses just the two producers. Both past native
    choices and the order of ordinary source beta steps may vary. -/
theorem expansion (pre : Steps (RefStep o) k openStart r)
    (named : CompleteMeetingKeys.key openSource r p n = some firstName) (seen : OpenLocalHistory.Exposes xs) :
    ∃ a : Bool → LambdaSocketRows.Answer,
      (∀ i, SocketRowHistory.At openSource openTickets xs i (a i)) ∧
      (∀ i, LambdaSocketRows.paths (a i) = openExpect i) ∧
      reader report openSource r p n xs (LambdaSocketRows.cells a) ∧
      BindingChoice.select (LambdaSocketRows.cells a) = some false ∧
      ∀ i j, ∃ w, OpenLocalHistory.window xs i = some w ∧
        OpenCopyCoordinates.read w (OpenLocalHistory.expected i j).occurrence = some (i,j) := by
  obtain ⟨tab,src⟩ := (BinaryCopyExamples.exists_iff BinaryCopyExamples.open_cert BinaryCopyExamples.open_native).mpr
    (SocketRowExposures.open_exposed seen)
  obtain ⟨q,a,z,name,ran,rows,rfl⟩ := src
  cases Option.some.inj (name.symm.trans BinaryCopyExamples.open_native)
  have src : SocketRowHistory.reports SocketRowHistory.At openSource openStart.net openKey xs (LambdaSocketRows.cells a) :=
    ⟨openTickets,a,z,BinaryCopyExamples.open_native,ran,rows,rfl⟩
  have pick := BinaryCopyExamples.open_select src
  have all_ (i j : Bool) := ((((BindingChoice.select_eq_some_iff ..).mp pick).2 false).mpr rfl i j).mp (Patch.supports_comm i j)
  have rd : GeneralPortReference.meaning openSource openStart.net openKey xs (LambdaSocketRows.cells a) :=
    ⟨.inl (.inl (BodyReportRegression.open_rows.mpr src).1),fun _ _ _ i j _ => all_ i j⟩
  refine ⟨a,rows,fun i => BinaryCopyExamples.geometry BinaryCopyExamples.open_cert (rows i),?_,pick,?_⟩
  · refine ⟨firstName,named,?_⟩
    rw [RefState.initialNet_of_steps pre]
    exact ⟨openKey,ancestry_name,rd⟩
  · intro i j
    obtain ⟨w,atW⟩ := Option.isSome_iff_exists.mp (seen i)
    exact ⟨w,atW,OpenCopyCoordinates.read_window atW j⟩

/-- Two different legal source histories expose the same four binding
    coordinates and the same paths within each lambda shell. The raw marks
    of the two source snapshots are not identified. -/
theorem two_histories (pre : Steps (RefStep o) k openStart r) (other : Steps (RefStep o') l openStart s)
    (left : CompleteMeetingKeys.key openSource r p n = some firstName)
    (right : CompleteMeetingKeys.key openSource s i j = some firstName)
    (first : OpenLocalHistory.Exposes xs) (second : OpenLocalHistory.Exposes ys) :
    ∃ a b : Bool → LambdaSocketRows.Answer,
      reader report openSource r p n xs (LambdaSocketRows.cells a) ∧
      reader report openSource s i j ys (LambdaSocketRows.cells b) ∧
      (∀ side, LambdaSocketRows.paths (a side) = LambdaSocketRows.paths (b side)) ∧
      ∀ x y, ∃ w v, OpenLocalHistory.window xs x = some w ∧ OpenLocalHistory.window ys x = some v ∧
        OpenCopyCoordinates.read w (OpenLocalHistory.expected x y).occurrence = some (x,y) ∧
        OpenCopyCoordinates.read v (OpenLocalHistory.expected x y).occurrence = some (x,y) := by
  obtain ⟨a,_,aPath,aTab,_,aw⟩ := expansion pre left first
  obtain ⟨b,_,bPath,bTab,_,bw⟩ := expansion other right second
  refine ⟨a,b,aTab,bTab,fun side => (aPath side).trans (bPath side).symm,?_⟩
  intro x y
  obtain ⟨u,hu,cu⟩ := aw x y
  obtain ⟨v,hv,cv⟩ := bw x y
  exact ⟨u,v,hu,hv,cu,cv⟩

theorem only_comm (pre : Steps (RefStep o) k openStart r)
    (named : CompleteMeetingKeys.key openSource r p n = some firstName) :
    Justifies (reader report) openSource r p n b ↔ b = false := by
  rw [CompleteKeyDecisions.at_key named,RefState.initialNet_of_steps pre]
  exact CompleteKeyTraceExample.OpenBinding.first_read _

/-- Across all placements and all maximal report-admitted schedules the
    inner variable is bound by the inner lambda. The bare reader happens
    to be sufficient on this example. The exact time is placement-specific. -/
theorem all_schedules (A : Placement) :
    ∃ steps, 21 ≤ steps ∧ steps ≤ 40 ∧
      ∀ {out}, MaximalRun (Unlabelled (Fires (reader report) openSource)) (refInit A openSource) out →
        ∃ u, out = some (steps,u) ∧ Readback.graphRoot? (graphOf u.net) = some intended ∧
          ¬ bareReferenceObservation.denotes u captured := by
  obtain ⟨z,_,halt,lo,hi,root,_⟩ := CompleteKeyTraceExample.OpenBinding.halting A
  have single := (SourceTraceDecisions.checks halt.1).mp
    (SourceTraceDecisions.checks_of_consistent (fun x y => consistent x y) halt.1)
  refine ⟨_,lo,hi,fun run => ?_⟩
  obtain ⟨u,same,_,bare⟩ := SourceTraceMeetings.schedules OpenPlacementResult.closed halt single run
  simp only [List.length_reverse] at same
  have atU : Readback.graphRoot? (graphOf u.net) = some intended := bare.symm ▸ root
  refine ⟨u,same,atU,?_⟩
  intro bad
  have cap := (Readback.graphRoot_spec _ _).mp (show GraphReadsRoot (graphOf u.net) captured from bad)
  exact (by decide : intended ≠ captured) (Option.some.inj (atU.symm.trans cap))

/-- Compare the precise binder being tested with a real access query on
    Flatency's terminal graph. Existence of a normal form is a conclusion. -/
theorem upstream_binder :
    ∃ h : Lamping.Lambda.HasNF (LampingProjection.encode openSource),
      NeededResultSpec.result OpenPlacementResult.closed h = LampingProjection.encode intended ∧
      ∀ addr, LampingProjection.AccessBinds (LampingNeededCertificate.target OpenPlacementResult.closed h).net
        (.inl ()) [.body,.arg,.body] addr ↔ addr = [.body,.arg] := by
  have ct := OpenPlacementResult.closed
  have nf := OpenTerminalChoice.source_nf
  obtain ⟨h,rd⟩ := (NeededResultSpec.graph_result_iff ct).mp ((LampingProjection.lampingResult_iff ct).mpr nf)
  refine ⟨h,rd,fun addr => ?_⟩
  rw [LampingProjection.accessBinds_iff _ _ (LampingNeededCertificate.matches_nf ct h nf)]
  change some ([Branch.body,.arg] : Addr) = some addr ↔ addr = [.body,.arg]
  simp [eq_comm]

end S8S10.PortOrigin.CompleteOpenBindings
