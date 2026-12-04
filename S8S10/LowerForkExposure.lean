import S8S10.ThreeUseResidualBindings
import S8S10.SourceHistoryTrace

namespace S8S10.PortOrigin.LowerForkExposure

open ThreeUseLocalDomain (source)
open ThreeUseResidualBindings (delayed lowerState afterLower)
open SourceHistoryTrace (Checked)

/-- The delayed all-LAPP schedule first commits the root fork at 12/13.
    Its right-hand copy has already spread at the child compiler fork. -/
def frames := lowerState.past.reverse

theorem history :
    frames.map (fun f => (f.positiveId,f.negativeId,f.action.pairing)) =
      [(1,0,none),(2,8,none),(7,5,none),(3,9,none),(4,14,none),(10,16,none),
       (11,6,none),(12,13,some true)] := by decide +kernel

/-- The upper spread allocates 10 and 11 as copies of lambda 7. The lower
    spread consumes 11 and fork 6, allocating the fan fronts at 18+2/18+3. -/
theorem producers :
    let born := fun p n => (IdentityForkRecognition.producer p n lowerState.past).map
      (fun (f,older) => (f.positiveId,f.negativeId,f.before.nextId,older.length))
    born 20 21 = some (11,6,18,6) ∧
    (IdentityForkRecognition.producer 12 13 delayed.past).map
      (fun (f,older) => (f.positiveId,f.negativeId,f.before.nextId,older.length)) =
      some (7,5,10,2) ∧
    Readback.mate (refInit allLAPP source).net (.port 5 2) = some (.port 6 0) ∧
    (refInit allLAPP source).net.nodes.lookup 11 = none ∧
    (nativeRhs false .lam .dupNeg).bind (fun rhs => rhs.nodes.lookup 1) = some .lam ∧
    (nativeRhs false .lam .dupNeg).bind (fun rhs => Readback.mate rhs (.port 1 0)) = some (.pin 3)
    := by decide +kernel

theorem upper_recognized :
    (IdentityForkRecognition.locate delayed 12 13).isSome = true := by decide +kernel

private theorem prefix_for (o : Oracle) (ann : o delayed 12 13 = true) :
    Schedule.Trace (RefFire o) frames (refInit allLAPP source) lowerState := by
  obtain ⟨pre,_,live⟩ := ThreeUseResidualBindings.delayed_reachable o
  have rule : nativeRhs (o delayed 12 13) .dupPos .dupNeg = some ((nativeRhs true .dupPos .dupNeg).getD default) := by
    rw [ann]
    rfl
  have edge := RefFire.fire (oracle := o) live rule
  simp only [frameOf,ann] at edge
  have next : RefStep o delayed lowerState := ⟨_,edge⟩
  have full : Schedule.Steps (RefStep o) 8 (refInit allLAPP source) lowerState := pre.snoc next
  obtain ⟨fs,path,_⟩ := full.labels
  have hist : lowerState.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace path
  simpa only [frames,hist,List.reverse_reverse] using path

/-- All eight frames, including the first ANN, have a source-checked replay
    from compilation. The active pair at its endpoint is the next query. -/
theorem checked :
    Schedule.Trace (Checked source) frames (refInit allLAPP source) lowerState := by
  apply (SourceHistoryTrace.checked_iff_extremes ThreeUseLocalDomain.closed HistoryOracle.witness).mpr
  obtain ⟨⟨cut,d⟩,hit⟩ := Option.isSome_iff_exists.mp upper_recognized
  have pre := (ThreeUseResidualBindings.delayed_reachable FrontCopyFanHistory.compareRequests).1
  have ann := (IdentityForkOracle.classified ThreeUseLocalDomain.closed pre hit).2.2.2
  have known := (IdentityForkOracle.combined_answer HistoryOracle.witness ThreeUseLocalDomain.closed pre).mpr
    ⟨Or.inr upper_recognized,ann⟩
  exact ⟨prefix_for _ (by simp [IdentityForkReplay.oracle,known]),
    prefix_for _ (by simp [IdentityForkReplay.oracle,known])⟩

theorem lower_missed :
    HistoryOracle.locate lowerState 20 21 = none ∧
    IdentityForkRecognition.locate lowerState 20 21 = none := by
  exact ⟨by rfl,by rfl⟩

theorem lower_fallback (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (fallback : Oracle) :
    IdentityForkReplay.oracle provide fallback lowerState 20 21 = fallback lowerState 20 21 := by
  simp [IdentityForkReplay.oracle,IdentityForkOracle.combined,HistoryOracle.queryWith,
    IdentityForkOracle.query,lower_missed.1,lower_missed.2]

/-- At the very same occurrence the older residual-aware source table selects
    ANN. Its refinement accounts for the two lexical wires in the upper cell. -/
theorem lower_answer :
    HistoryOracle.LiveFan lowerState 20 21 ∧
    ThreeUseResidualBindings.classifyEncounter lowerState.past 20 21 = some true ∧
    BindingChoice.select (ThreeUseResidualBindings.readAtEncounter lowerState.past 20 21) = some true ∧
    RefStep (fun _ _ _ => true) lowerState afterLower := by
  obtain ⟨bit,choice,edge⟩ := ThreeUseResidualBindings.lower_step
  rw [ThreeUseResidualBindings.lower_selects_ann] at choice
  cases choice
  have hit := ThreeUseResidualBindings.classify_concrete.2
  exact ⟨ThreeUseResidualBindings.lower_active,hit,ThreeUseResidualBindings.selected_classified hit,edge⟩

/-- Neither possible commitment at 20/21 extends this source-checked prefix,
    even though the lexical table and the native ANN step above both exist. -/
theorem lower_unsupported (bit : Bool) :
    ¬ SourceHistoryCompletion.Supported source lowerState 20 21 bit := by
  have path := (SourceHistoryTrace.checked_iff_extremes ThreeUseLocalDomain.closed HistoryOracle.witness).mp checked
  rw [← SourceHistoryCompletion.combined_iff HistoryOracle.witness ThreeUseLocalDomain.closed path.1.steps]
  simp [IdentityForkOracle.combined,HistoryOracle.queryWith,IdentityForkOracle.query,lower_missed.1,lower_missed.2]

theorem no_checked_crossing (pos : f.positiveId = 20) (neg : f.negativeId = 21)
    (pairing : f.action.pairing = some bit) : ¬ Checked source lowerState f u := by
  exact fun step => lower_unsupported bit (pos ▸ neg ▸ step.2 bit pairing)

end S8S10.PortOrigin.LowerForkExposure
