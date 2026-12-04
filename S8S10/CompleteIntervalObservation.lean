import S8S10.OneTraceReference
import S8S10.ResidualRequestReadback

namespace S8S10.PortOrigin.CompleteIntervalObservation

open Schedule (Trace Steps)
open CompleteMeetingKeys (ancestry)
open BilateralPortAncestry (Origin)
open TotalProducerHistory (Tree extract)
open CompiledSiteNames (Name)
open ResidualRequests (Descriptor)
open GroupedStackOrder (Key)
open GroupedRequestMachine (erase)
open CompleteKeySpecification (decorated)
open SoleFanAncestry (separate ancestor)

private def requestKey (d : Descriptor) : Key := (d.owner,d.base.cut)
private def originalKey (q : SourceIntervalReadback.Key) : Key := (.source q.1,q.2)
private theorem original_inj : Function.Injective originalKey := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  simpa [originalKey] using eq

/-- Before any fan/fan step, spreading an interval changes neither its
    owner nor its cut. This comparison also covers missing ancestor lookups. -/
private theorem unshared (origin : Nat → Option SourceForkRequests.Request)
    (sep : separate fs = true) (n : Nat) :
    (ResidualRequests.history origin fs n).map requestKey =
      ((ancestor fs n).bind origin).map (fun q => originalKey (SourceIntervalReadback.key q)) := by
  induction fs generalizing n with
  | nil =>
    cases h : origin n <;> simp [ResidualRequests.history,ancestor,h,requestKey,originalKey,SourceIntervalReadback.key,Descriptor.initial]
  | cons f fs ih =>
    have each := Bool.and_eq_true_iff.mp (show (f.action.pairing.isNone && separate fs) = true from sep)
    have no := Option.isNone_iff_eq_none.mp each.1
    simp only [ResidualRequests.history,ResidualRequests.advance,ancestor,no,Option.isSome_none,Bool.false_eq_true,if_false]
    split
    · split
      · rfl
      · exact ih each.2 _
    · split
      · simpa only [Option.map_map,Function.comp_def,requestKey,Descriptor.asFront] using ih each.2 f.positiveId
      · split
        · simpa only [Option.map_map,Function.comp_def,requestKey,Descriptor.asFront] using ih each.2 f.negativeId
        · rfl

theorem separate_keys (sep : separate r.past = true) (n : Nat) :
    ResidualRequests.keyAt r n = ((SourceIntervalReadback.request? r n).map SourceIntervalReadback.key).map originalKey := by
  have h := unshared (fun i => (SourcePlacementRecovery.fork? r i).bind SourceForkRequests.fromOrigin) sep n
  unfold ResidualRequests.keyAt ResidualRequests.requestAt
  rw [show (fun d : Descriptor => (d.owner,d.base.cut)) = requestKey from rfl,h]
  cases a : ancestor r.past n <;> simp [SourceIntervalReadback.request?,sep,a,guard,Option.map_map,Function.comp_def]

/-- The readback needs only the grouped request attached to each surviving
    fan. Complete producers are interpreted using the recovered source tree. -/
def adapt (B : Placement) (t : Term) : TotalProducerPolicy.Node Name → GroupedRequestMachine.Node
  | .core tag tr => .core tag ((tr.bind (ancestry B t)).map (fun x => .fork x.descriptor.physical))
  | .manager _ m => nomatch m

abbrev layout (A : Placement) (t : Term) := SourcePlacementRecovery.fromGraph (compileRoot A t)

private def raw (A : Placement) (t : Term) (r : RefState) :=
  (TotalProducerPolicy.decode (compileRoot A t) (CompleteKeySpecification.seed A t) r).mapLabels (adapt (layout A t) t)

private theorem plain : erase (raw A t r) = r.net := by
  cases r with | mk net fs =>
    cases net
    simp [raw,TotalProducerPolicy.decode,TotalProducerPolicy.decorate,erase,Net.mapLabels,
      List.map_map,Function.comp_def,adapt,GroupedRequestMachine.eraseTag]

private theorem nodup (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    ((raw A t r).nodes.map Prod.fst).Nodup := by
  simpa [raw,TotalProducerPolicy.decode,TotalProducerPolicy.decorate,Net.mapLabels,List.map_map,Function.comp_def]
    using ReachableNodeIds.of_wellFormed (reference_compiled_wellFormed ct pre)

private theorem lookup_mapped (net : Net Tag) (book : Nat → Tag → TotalProducerPolicy.Record Name)
    (f : TotalProducerPolicy.Node Name → GroupedRequestMachine.Node)
    (ids : (((TotalProducerPolicy.decorate net book).mapLabels f).nodes.map Prod.fst).Nodup)
    (resident : (i,tag) ∈ net.nodes) (name : book i tag = some tr) :
    ((TotalProducerPolicy.decorate net book).mapLabels f).nodes.lookup i = some (f (.core tag (some tr))) := by
  apply (GroupedKeyedObservation.lookup_spec ids).mpr
  apply List.mem_map.mpr
  refine ⟨(i,.core tag (some tr)),?_,rfl⟩
  exact List.mem_map.mpr ⟨(i,tag),resident,by simp [name]⟩

set_option maxHeartbeats 1800000 in
private theorem keys (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (look : RootRequestAgreement.Queried (erase (raw A t r)) i) :
    GroupedStackOrder.keyAt (raw A t r) i = ResidualRequests.keyAt r i := by
  rw [plain] at look
  obtain ⟨tag,live,fan⟩ := SoleFanSuffix.queried look
  have recovers : compileRoot (layout A t) t = compileRoot A t :=
    SourcePlacementRecovery.compile_recovered ct (Steps.nil (R := RefStep (fun _ _ _ => false)) (s := refInit A t))
  have preB : Steps (RefStep o) k (refInit (layout A t) t) r := by
    simpa only [refInit,recovers] using pre
  obtain ⟨x,orig,req,_⟩ := BilateralPortAncestry.live ct preB live fan
  have total : TotalProducerHistory.Total (compileRoot A t) (CompleteKeySpecification.seed A t) := by
    intro id _ resident
    exact CompiledSiteNames.seed_total (recovers.symm ▸ resident)
  obtain ⟨tr,hit⟩ := TotalProducerHistory.total total pre live
  have a : ancestry (layout A t) t tr = some x := (CompleteMeetingKeys.ancestry_eq hit).symm.trans orig
  have inside := lookup_mapped r.net (extract (CompiledSiteNames.seed (layout A t) t) (compileRoot A t) r.past)
    (adapt (layout A t) t) (nodup ct pre) live hit
  change (raw A t r).nodes.lookup i = some (adapt _ _ (.core tag (some tr))) at inside
  simp only [adapt,Option.bind_some,a,Option.map_some] at inside
  simp [GroupedStackOrder.keyAt,inside,ResidualRequests.keyAt,req,Descriptor.physical,GroupedRequestOrigins.Label.request]

/-- The grouped stack reader operating solely on the complete producer graph. -/
def stackAt (A : Placement) (t : Term) (graph : Graph (TotalProducerPolicy.Node Name)) (fuel : Nat) :=
  GroupedKeyedObservation.atFuel (Graph.mapLabels (adapt (layout A t) t) graph) fuel

theorem residual_fuel (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (fuel : Nat) :
    ResidualRequestReadback.atFuel r fuel = stackAt A t (decorated A t r) fuel := by
  change _ = GroupedKeyedObservation.atFuel (graphOf (raw A t r)) fuel
  rw [GroupedKeyedObservation.representative _ (nodup ct pre)]
  have eq := RootRequestAgreement.read_eq (raw A t r) (ResidualRequests.keyAt r) id Function.injective_id
    (fun i q => by simpa using keys ct pre q) fuel [] (fun _ => []) (fun _ => []) (.pin 0) (fun _ => rfl)
  rwa [plain] at eq

theorem interval_fuel (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (sep : separate r.past = true) (fuel : Nat) :
    SourceIntervalReadback.atFuel r fuel = stackAt A t (decorated A t r) fuel := by
  change _ = GroupedKeyedObservation.atFuel (graphOf (raw A t r)) fuel
  rw [GroupedKeyedObservation.representative _ (nodup ct pre)]
  simp only [SourceIntervalReadback.atFuel,sep,guard,ite_true,pure,Bind.bind,Option.bind]
  have eq := RootRequestAgreement.read_eq (raw A t r) (fun i => (SourceIntervalReadback.request? r i).map SourceIntervalReadback.key)
    originalKey original_inj (fun i q => (keys ct pre q).trans (separate_keys sep i)) fuel [] (fun _ => []) (fun _ => []) (.pin 0) (fun _ => rfl)
  rwa [plain] at eq

/-- Both branches of IntervalRoot.shared can be read on the very same
    decorated graph. No test about the chronological presence of a prior
    fan/fan interaction is needed on the right. -/
theorem factor (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (v : Term) :
    ResidualRequestReadback.observation.denotes r v ↔
      RetainedRoot.atRoot (graphOf r.net) (fun w => ∃ fuel, stackAt A t (decorated A t r) fuel = some w) v := by
  change RetainedRoot.atRoot (graphOf r.net) (IntervalRoot.shared ResidualRequests.keyAt r) v ↔ _
  unfold RetainedRoot.atRoot
  split
  · rfl
  · unfold IntervalRoot.shared
    split
    next sep => exact exists_congr fun fuel => (congrArg (· = some v) (interval_fuel ct pre sep fuel)).to_iff
    next => exact exists_congr fun fuel => (congrArg (· = some v) (residual_fuel ct pre fuel)).to_iff

theorem across (ct : t.Closed) (l : Steps (RefStep o) k (refInit A t) r)
    (h : Steps (RefStep o') j (refInit A t) s)
    (same : decorated A t r = decorated A t s) (v : Term) :
    ResidualRequestReadback.observation.denotes r v ↔ ResidualRequestReadback.observation.denotes s v := by
  have erased : graphOf r.net = graphOf s.net := by
    simpa only [decorated,TotalProducerPolicy.erase] using congrArg (Graph.mapLabels Cell.coreTag) same
  rw [factor ct l,factor ct h,same,erased]

theorem stable (D : CompleteKeyReference.Reports) : OneTraceReference.Stable D ResidualRequestReadback.observation := by
  intro A t fs hs r s ct first second same v
  obtain ⟨_,left⟩ := FiniteNativeReplay.fixed first.1
  obtain ⟨_,right⟩ := FiniteNativeReplay.fixed second.1
  exact across ct left.steps right.steps same v

theorem reference (D : CompleteKeyReference.Reports) :
    CompleteKeySpecification.Contract D ResidualRequestReadback.observation ↔
      OneTraceReference.Samples D ResidualRequestReadback.observation ∧ OneTraceReference.WithoutHalt D ∧
        ReachableSourceReference.ExpansionClosed (CompleteKeyReference.reader D) := by
  rw [OneTraceReference.contract_iff]
  exact ⟨fun ⟨s,w,_,e⟩ => ⟨s,w,e⟩,fun ⟨s,w,e⟩ => ⟨s,w,stable D,e⟩⟩

end S8S10.PortOrigin.CompleteIntervalObservation
