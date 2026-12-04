import S8S10.CompleteKeySpecification

namespace S8S10.PortOrigin.CompleteKeyTraceCoverage

open CompleteKeyReference (Reports reader)
open CompleteKeyDecisions (Selects)
open CompleteMeetingKeys (Key key)
open CompleteKeySpecification (seed decorated)
open TotalProducerPolicy (events oracle)
open Schedule (Trace Steps Unlabelled MaximalRun)
open SourceTableSemantics (Fires Justifies)

abbrev Choice := TotalProducerPolicy.Policy CompiledSiteNames.Name
abbrev policy (A : Placement) (t : Term) (pick : Choice) :=
  oracle (compileRoot A t) (seed A t) pick

def fan (k : Key) (d : Bool) : ProducerEventDiamond.Event (TotalProducerPolicy.Record CompiledSiteNames.Name) Empty :=
  ⟨.core .dupPos (some k.1),.core .dupNeg (some k.2),⟨some (actionOf .dupPos .dupNeg d),0⟩⟩

/-- Inspect only fan events in the one supplied finite trace. Source reports
    must justify the indicated bit and exclude the alternative at those names. -/
def Checked (D : Reports) (A : Placement) (t : Term) (fs : List Frame) : Prop :=
  ∀ k d, fan k d ∈ events (compileRoot A t) (seed A t) [] fs →
    ∀ b, Selects D t (compileRoot A t) k b ↔ d = b

theorem waiting (ct : t.Closed) (path : Trace (RefFire (policy A t pick)) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net) (ok : Checked D A t fs)
    (pre : Steps (RefStep (policy A t pick)) j (refInit A t) r) (live : HistoryOracle.LiveFan r p n) (b : Bool) :
    Justifies (reader D) t r p n b ↔ policy A t pick r p n = b := by
  obtain ⟨k,named⟩ := CompleteMeetingKeys.total ct pre live
  obtain ⟨pos,neg⟩ := CompleteMeetingKeys.key_iff.mp named
  have init_ := RefState.initialNet_of_steps pre
  simp only [CompleteMeetingKeys.vertex,SourcePlacementRecovery.placement,init_] at pos neg
  have mem := TotalProducerPolicy.active_mem (g := compileRoot A t) (base := seed A t) (choose := pick)
    (compileRoot_wellFormed A t ct) path ((ref_terminal_iff _ _).mpr halt) pre live
  rw [CompleteKeyDecisions.at_key named,init_]
  apply ok
  simpa only [fan,TotalProducerPolicy.event,frameOf,actionOf,seed,pos,neg] using mem

/-- Other schedules need no separate port certificates for this input. The
    proof also handles source-justified prefixes that have not fired a waiting
    pair yet, by equality of the two transition relations from the initial net. -/
theorem agreement (ct : t.Closed) (path : Trace (RefFire (policy A t pick)) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net) (ok : Checked D A t fs) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires (reader D) t) (RefFire (policy A t pick)) := by
  intro j r pre f u
  constructor
  · rintro ⟨⟨_,native⟩,allowed⟩
    exact SourcePrefixReplay.switch_step native (fun b bit =>
      (waiting ct path halt ok pre (SourcePrefixReplay.fan_active native bit) b).mp (allowed b bit))
  · intro native
    exact SourceTableSemantics.of_justified native (fun b bit =>
      (waiting ct path halt ok pre (SourcePrefixReplay.fan_active native bit) b).mpr (SourceTableReference.recorded native bit))

theorem schedules (ct : t.Closed) (path : Trace (RefFire (policy A t pick)) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net) (ok : Checked D A t fs)
    (run : MaximalRun (Unlabelled (Fires (reader D) t)) (refInit A t) out) :
    ∃ u, out = some (fs.length,u) ∧ decorated A t u = decorated A t z ∧ graphOf u.net = graphOf z.net :=
  TotalProducerPolicy.all_schedules (compileRoot_wellFormed A t ct) path.steps
    ((ref_terminal_iff _ _).mpr halt) ((SourceAllowedRuns.AgreesFrom.maximal (agreement ct path halt ok)).mp run)

end S8S10.PortOrigin.CompleteKeyTraceCoverage
