import S8S10.LastSplitExamples
import S8S10.FanReadRegion
import S8S10.LocalFanPatchReadCollision

namespace S8S10.PortOrigin.LastSplitRead

open LastSplitDecision (Request policy)
open GroupedRequestOrigins (History)
open GroupedRequestMachine (Node)
open RepeatedAllScheduleContacts (endpoint frames)
open RepeatedSource (source)
open RepeatedTrace (initial placement)
open RepeatedCoverageFrontier (closed)

/-- Encode a compact key for the graph reader. The copy constructor makes
    the most recent copier and its arm visible as part of the stack name. -/
def owner : Option (Source.Addr × Bool) → History
  | none => .source []
  | some (cut,arm) => .copy (.source cut) [if arm then [.arg] else [.fn]] (.source [])

def node : LocalFanPatch.Node Request → Node
  | .core tag rec => .core tag (rec.map fun q => .fork ⟨owner q.last,q.cut,⟨[],[]⟩⟩)
  | .manager _ m => nomatch m

def atFuel (g : Graph (LocalFanPatch.Node Request)) :=
  GroupedKeyedObservation.atFuel (Graph.mapLabels node g)

def observes (g : Graph (LocalFanPatch.Node Request)) :=
  RetainedRoot.physical (Graph.mapLabels node g)

def compact (r : RefState) := (LocalFanPatch.decode policy r).mapLabels node
def checked (r : RefState) (k : Nat) := FanReadRegion.check (compact r) (FrontCopyReplay.decode r) k (.pin 0)

theorem erase (r : RefState) : GroupedRequestMachine.erase (compact r) = r.net := by
  obtain ⟨⟨ns,ws⟩,past⟩ := r
  simp [compact,LocalFanPatch.decode,LocalFanPatch.decorate,GroupedRequestMachine.erase,
    Net.mapLabels,node,GroupedRequestMachine.eraseTag,List.map_map,Function.comp_def]

/-- The runtime observer takes only the physical graph. The finite
    inspection is a proof certificate for agreement, including failed reads. -/
theorem agreement (ct : t.Closed) (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (ok : checked r k = true) (g : Graph (LocalFanPatch.Node Request))
    (rep : graphOf (LocalFanPatch.decode policy r) = g) :
    (∀ fuel, atFuel g fuel = AmbientHistoryRead.atFuel r fuel) ∧
      ∀ v, observes g v ↔ AmbientHistoryRead.denotes r v := by
  subst g
  have nd := ReachableNodeIds.of_wellFormed (reference_compiled_wellFormed ct pre)
  have left : ((compact r).nodes.map Prod.fst).Nodup := by
    simpa [compact,LocalFanPatch.decode,LocalFanPatch.decorate,Net.mapLabels,List.map_map,Function.comp_def] using nd
  have right : ((FrontCopyReplay.decode r).nodes.map Prod.fst).Nodup := by
    simpa [FrontCopyReplay.decode,GroupedRequestMachine.decorate,List.map_map,Function.comp_def] using nd
  have bare := GroupedRequestMachine.erase_decorate r.net (FrontCopyReplay.records r)
  have depths (fuel) : atFuel (graphOf (LocalFanPatch.decode policy r)) fuel = AmbientHistoryRead.atFuel r fuel := by
    change GroupedKeyedObservation.atFuel (graphOf (compact r)) fuel = _
    rw [AmbientHistoryRead.agreement ct pre,GroupedKeyedObservation.representative _ left,
      AmbientCopyObservation.representative _ right]
    exact FanReadRegion.sound ((erase r).trans bare.symm) ok _ _ _ _
  refine ⟨depths,fun v => ?_⟩
  change RetainedRoot.atRoot (graphOf (GroupedRequestMachine.erase (compact r))) _ v ↔ _
  unfold AmbientHistoryRead.denotes
  rw [erase]
  unfold RetainedRoot.atRoot
  split
  · rfl
  · exact exists_congr fun fuel => congrArg (· = some v) (depths fuel) |>.to_iff

def prefixState (i : Nat) := Nat.repeat (ReferenceDriver.tick FrontCopyFanHistory.compareRequests) i initial

private theorem reached (i : Nat) : Schedule.Trace (RefFire FrontCopyFanHistory.compareRequests)
    (prefixState i).past.reverse initial (prefixState i) := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix FrontCopyFanHistory.compareRequests i initial
  obtain ⟨fs,run,_⟩ := pre.labels
  have history : (prefixState i).past = fs.reverse ++ [] := FixedReference.past_of_trace run
  simpa only [history,List.append_nil,List.reverse_reverse] using run

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem all_checked : ∀ i : Fin 40, checked (prefixState i) 6 = true := by decide +kernel

attribute [local irreducible] prefixState RepeatedAllScheduleContacts.frames RepeatedAllScheduleContacts.endpoint

/-- The initial state, each intermediate charged prefix, and the final graph
    of this physical schedule use one graph-only observer at every fuel. -/
theorem repeated_prefix (i : Fin 40) :
    let r := prefixState i
    let g := graphOf (LocalFanPatch.decode policy r)
    Schedule.Trace (Fire (LocalFanPatch.machine policy)) (r.past.reverse.map GroupedReferenceProjection.charge)
      (graphOf ((LocalFanPatch.implementation policy).initial placement source)) g ∧
    (∀ fuel, atFuel g fuel = AmbientHistoryRead.atFuel r fuel) ∧
    ∀ v, observes g v ↔ AmbientHistoryRead.denotes r v := by
  have pre := reached i
  have strict := (RepeatedPinRead.pool .nil pre).1
  have native := (SourceDecisionView.exact_iff_traces.mp LastSplitExamples.repeated_exact
    ⟨rfl,rfl⟩ _ _).mpr strict
  have physical := LocalFanPatch.native_trace policy native
  rw [LocalFanPatch.init_eq policy closed] at physical
  exact ⟨physical,agreement closed pre.steps (all_checked i) _ rfl⟩

open HistoryOracle.RepeatedFullRuns (source_normal normalForm)

theorem repeated_maximal (run : Schedule.MaximalRun (RunStep (LocalFanPatch.implementation policy))
    (start _ placement source closed) out) :
    ∃ h, out = some (39,h) ∧ (∀ v, observes h.val v ↔ source.NormalFormOf v) ∧
      ∀ {cs}, Schedule.Trace (LiveFire (LocalFanPatch.implementation policy)) cs (start _ placement source closed) h →
        Cost.work 0 cs = 39 := by
  have pre := RepeatedAllScheduleContacts.full
  have ht := RepeatedAllScheduleContacts.halted
  have strict := (RepeatedPinRead.pool .nil pre).1
  have path := (SourceDecisionView.exact_iff_traces.mp LastSplitExamples.repeated_exact
    ⟨rfl,rfl⟩ _ _).mpr strict
  have stop := (ref_terminal_iff (LocalFanPatch.oracle policy) endpoint).mpr ((ref_terminal_iff _ endpoint).mp ht)
  obtain ⟨h,done_,rep,work⟩ := LocalFanPatch.maximal policy closed path stop run
  obtain ⟨len,ref⟩ := RepeatedCoverageFrontier.terminal_read pre.steps ht
  have checkedEnd : checked endpoint 6 = true := by decide +kernel
  have root := (agreement closed pre.steps checkedEnd _ rep.symm).2
  refine ⟨h,len ▸ done_,fun v => ?_,fun tr => by simpa only [noManagers,len] using work tr⟩
  rw [root,AmbientHistoryRead.root_agreement closed pre.steps]
  change AmbientCopySpec.reference.denotes endpoint v ↔ _
  rw [ref]
  exact ⟨fun eq => eq ▸ source_normal,fun nf => source_normal.unique nf⟩

/-- Two interleaved-copy inputs have isomorphic bare terminals. The same
    compact reader distinguishes their binders with an actual stack read. -/
theorem interleaved (s : Bool) (run : Schedule.MaximalRun (RunStep (LocalFanPatch.implementation policy))
    (start _ LocalFanPatchReadCollision.eager (LocalFanPatchReadCollision.term s) (LocalFanPatchReadCollision.closed s)) out) :
    ∃ h, out = some (19,h) ∧ Readback.graphRoot? (Graph.mapLabels LocalFanPatch.eraseNode h.val) = none ∧
      atFuel h.val 12 = some (LocalFanPatchReadCollision.normal s) ∧
      ∀ v, observes h.val v ↔ (LocalFanPatchReadCollision.term s).NormalFormOf v := by
  let z := LocalFanPatchReadCollision.last s
  let t := LocalFanPatchReadCollision.term s
  have both := InterleavedErasureCollision.reference_runs (LocalFanPatch.oracle policy)
  obtain ⟨pre,stop⟩ : Schedule.Steps (RefStep (LocalFanPatch.oracle policy)) 19
      (refInit LocalFanPatchReadCollision.eager t) z ∧ Schedule.Terminal (RefStep (LocalFanPatch.oracle policy)) z := by
    cases s <;> first | exact ⟨both.1,both.2.1⟩ | exact both.2.2
  obtain ⟨fs,path,len⟩ := pre.labels
  obtain ⟨h,done_,rep,_⟩ := LocalFanPatch.maximal policy (LocalFanPatchReadCollision.closed s) path stop run
  have plain : Readback.graphRoot? (graphOf z.net) = none := by cases s <;> decide +kernel
  have er := (congrArg (Graph.mapLabels LocalFanPatch.eraseNode) rep).trans (congrArg graphOf (LocalFanPatch.erase_decode policy z))
  have result : atFuel (graphOf (LocalFanPatch.decode policy z)) 12 = some (LocalFanPatchReadCollision.normal s) := by
    cases s <;> decide +kernel
  have value : observes (graphOf (LocalFanPatch.decode policy z)) (LocalFanPatchReadCollision.normal s) := by
    change RetainedRoot.atRoot (graphOf (GroupedRequestMachine.erase (compact z))) _ _
    simp only [erase,RetainedRoot.atRoot,plain]
    exact ⟨12,result⟩
  have nf : t.NormalFormOf (LocalFanPatchReadCollision.normal s) := by
    cases s <;> first | exact InterleavedErasureCollision.sources.2.2.1 | exact InterleavedErasureCollision.sources.2.2.2
  refine ⟨h,len ▸ done_,er ▸ plain,rep ▸ result,fun v => ?_⟩
  rw [rep]
  exact ⟨fun seen => RetainedRoot.physical_unique value seen ▸ nf,fun hv => nf.unique hv ▸ value⟩

end S8S10.PortOrigin.LastSplitRead
