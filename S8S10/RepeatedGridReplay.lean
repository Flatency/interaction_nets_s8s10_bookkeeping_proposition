import S8S10.FrontCopySourceChoices
import S8S10.GridOriginKeys
import S8S10.FrontCopyPrefixRead

namespace S8S10.PortOrigin.GridOrigin

def Machine.oracle : Machine → Oracle
  | .grouped => ResidualRequests.compareRequests
  | .frontCopy => FrontCopyFanHistory.compareRequests

end S8S10.PortOrigin.GridOrigin

namespace S8S10.PortOrigin.RepeatedGridReplay

open HistoryOracle (Located Site queryWith)
open Schedule (Steps Trace)

/-- Read the source binding matrix at each recognized occurrence. A fallback
    is consulted only outside the finite recognition domain. -/
def withSource (provide : (s : Site) → HistoryOracle.Observation s) (fallback : Oracle) : Oracle := fun r p n =>
  (queryWith provide r p n).getD (fallback r p n)

/-- The source matrix distinguishes the two dynamic binders. The producer at
    the fork endpoint witnesses the earlier COMM on this very prefix. -/
theorem grid (c : GridOrigin.Machine) (pre : Steps (RefStep c.oracle) k RepeatedTrace.initial r)
    (hit : RepeatedGridPorts.matchesAt r p n use = true)
    (seen : RepeatedBinderHistory.Exposes moves) :
    (∀ i j, RepeatedEarlyMeetings.gridProbe moves use r p n i j =
      some (if i == j then [RepeatedBinderHistory.expected j use] else [])) ∧
    (∀ bit, PreservesBinding (BindingChoice.binding (RepeatedEarlyMeetings.gridProbe moves use r p n)) bit ↔
      bit = true) ∧ c.oracle r p n = true := by
  have cells := RepeatedEarlyMeetings.grid_wires hit seen
  refine ⟨cells,(RepeatedEarlyMeetings.diagonal (w := fun _ j => RepeatedBinderHistory.expected j use) cells).2,
    ?_⟩
  cases c with
  | grouped => exact (GridOrigin.grouped pre hit).2.2
  | frontCopy => exact (GridOrigin.frontCopy pre hit).2.2

theorem supported (c : GridOrigin.Machine) (pre : Steps (RefStep c.oracle) k (refInit A t) r)
    (known : Located s r p n) : HistoryOracle.SupportedChoice r p n (c.oracle r p n) := by
  cases dom : SourceChoiceReplay.covered s with
  | true =>
    apply (SourceChoiceReplay.preserves known dom).mpr
    cases c with
    | grouped => rfl
    | frontCopy => exact (FrontCopySourceChoices.covered known dom).symm
  | false =>
    cases s <;> try contradiction
    case useGrid use =>
      obtain ⟨⟨_,_,prior⟩,live,hit⟩ := known
      have eq : (refInit A t).net = RepeatedTrace.initial.net :=
        (RefState.initialNet_of_steps pre).symm.trans (RefState.initialNet_of_steps prior)
      have same : refInit A t = RepeatedTrace.initial := congrArg (fun g => RefState.mk g []) eq
      have run := same ▸ pre
      rw [(grid c run hit RepeatedBinderHistory.defaultSeen).2.2]
      exact (HistoryOracle.query_iff prior).mp (HistoryOracle.query_at_grid prior live hit)

/-- All registered source probes agree with the local rule on its own reachable
    prefixes, including the two descendants of the binder crossing. -/
theorem agrees (c : GridOrigin.Machine) (provide : (s : Site) → HistoryOracle.Observation s)
    (pre : Steps (RefStep c.oracle) k (refInit A t) r) (p n : Nat) :
    withSource provide c.oracle r p n = c.oracle r p n := by
  cases h : HistoryOracle.locate r p n with
  | none => simp [withSource,queryWith,h]
  | some s =>
    have hit := (HistoryOracle.queryWith_iff provide pre).mpr (supported c pre ((HistoryOracle.locate_iff pre).mp h))
    simp [withSource,hit]

/-- Replay exactly the same frames on either side of a source-selected step.
    Both inclusions carry reachability in the actual candidate. -/
theorem trace_iff (c : GridOrigin.Machine) (provide : (s : Site) → HistoryOracle.Observation s)
    (pre : Steps (RefStep c.oracle) k (refInit A t) r) :
    Trace (RefFire (withSource provide c.oracle)) fs r u ↔ Trace (RefFire c.oracle) fs r u := by
  constructor
  · intro path
    induction path generalizing k with
    | nil => exact .nil
    | cons edge _ ih =>
      have step := OracleTransport.fire edge c.oracle (fun p n _ => (agrees c provide pre p n).symm)
      exact .cons step (ih (pre.snoc ⟨_,step⟩))
  · intro path
    exact OracleTransport.trace path pre (fun reach p n _ => agrees c provide reach p n)

/-- Every finite continuation of the supplied physical schedule, in particular
    a fan-free continuation after the source-selected ANN, has the same root
    reads as its reference replay. -/
theorem front_read (provide : (s : Site) → HistoryOracle.Observation s) (closed : t.Closed)
    (pre : Steps (RefStep FrontCopyFanHistory.compareRequests) k (refInit A t) r)
    (path : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FrontCopyReplay.decode r)) target) :
    ∃ fs u, Trace (RefFire (withSource provide GridOrigin.Machine.frontCopy.oracle)) fs r u ∧
      cs = fs.map GroupedReferenceProjection.charge ∧ graphOf (FrontCopyReplay.decode u) = target ∧
      (∀ fuel, FrontCopyTerminal.atFuel u fuel = GroupedKeyedObservation.atFuel target fuel) ∧
      ∀ v, FrontCopyTerminal.fanObservation.denotes u v ↔ RetainedRoot.physical target v := by
  obtain ⟨fs,u,trace,rest⟩ := FrontCopyPrefixRead.lift closed pre path
  exact ⟨fs,u,(trace_iff .frontCopy provide pre).mpr trace,rest⟩

/-- Fix the actual grid crossing before quantifying over the source development,
    fallback, and subsequent physical schedule. No later choice can change
    either endpoint of the crossing or the observation at a quiet prefix. -/
theorem after_grid (pre : Steps (RefStep FrontCopyFanHistory.compareRequests) k RepeatedTrace.initial r)
    (active : HistoryOracle.LiveFan r p n) (hit : RepeatedGridPorts.matchesAt r p n use = true) :
    ∃ f u, f.positiveId = p ∧ f.negativeId = n ∧ f.action = actionOf .dupPos .dupNeg true ∧
      Fire FrontCopyMachine.machine (graphOf (FrontCopyReplay.decode r)) (GroupedReferenceProjection.charge f)
        (graphOf (FrontCopyReplay.decode u)) ∧
      ∀ (provide : (s : Site) → HistoryOracle.Observation s) (fallback : Oracle) {cs target},
        Trace (Fire FrontCopyMachine.machine) cs (graphOf (FrontCopyReplay.decode u)) target →
        FirstCommPhysicalPrefixes.NoMeeting cs →
        ∃ fs v, Trace (RefFire (withSource provide fallback)) (f :: fs) r v ∧
          cs = fs.map GroupedReferenceProjection.charge ∧
          (∀ fuel, FrontCopyTerminal.atFuel v fuel = GroupedKeyedObservation.atFuel target fuel) ∧
          ∀ t, FrontCopyTerminal.fanObservation.denotes v t ↔ RetainedRoot.physical target t := by
  have closed : RepeatedSource.source.Closed :=
    (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
  let o := FrontCopyFanHistory.compareRequests
  have bit : o r p n = true := (GridOrigin.frontCopy pre hit).2.2
  obtain ⟨rhs,chosen⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl (o r p n))
  have edge := RefFire.fire (oracle := o) active chosen
  obtain ⟨_,run,_⟩ := pre.labels
  obtain ⟨_,g,_,_,rel⟩ := FrontCopyFanRefinement.refinement.replayTrace run
    (FrontCopyFanRefinement.refinement.initial RepeatedTrace.placement _ closed)
  have physical := FrontCopyReplay.native_step
    ((FrontCopyFanRefinement.fire_iff (A := RepeatedTrace.placement) closed pre).mp edge)
    (FrontCopyAvailability.enabled_total g _ rel.1.2)
  refine ⟨_,_,rfl,rfl,congrArg (actionOf .dupPos .dupNeg) bit,physical,?_⟩
  intro provide fallback cs target path quiet
  let src := withSource provide fallback
  have query := (HistoryOracle.queryWith_iff provide pre).mpr
    ((HistoryOracle.query_iff pre).mp (HistoryOracle.query_at_grid pre active hit))
  have selected : src r p n = o r p n := by simp [src,withSource,query,bit]
  have actual := RefFire.fire (oracle := src) active (selected.symm ▸ chosen)
  obtain ⟨fs,v,tail,charges,_,fuel,root⟩ := FrontCopyPrefixRead.lift (A := RepeatedTrace.placement)
    closed (pre.snoc ⟨_,edge⟩) path
  have off (h) (mem : h ∈ fs) : h.action.pairing = none :=
    quiet (GroupedReferenceProjection.charge h) (charges ▸ List.mem_map_of_mem (f := GroupedReferenceProjection.charge) mem)
  refine ⟨fs,v,.cons ?_ (FixedReference.switch_trace tail off src),charges,fuel,root⟩
  simpa only [frameOf,selected] using actual

end S8S10.PortOrigin.RepeatedGridReplay
