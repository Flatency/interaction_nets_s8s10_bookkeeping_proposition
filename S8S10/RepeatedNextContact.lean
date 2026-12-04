import S8S10.RepeatedJointHistory
import S8S10.RepeatedOperandInterval

namespace S8S10.PortOrigin.RepeatedNextContact

open Schedule (Trace Steps)
open FirstCommPhysicalPrefixes (NoMeeting)
open RepeatedNewbornObservation (sourceSite source_cells)
open RepeatedHistoryExtension (wire)
open RepeatedJointHistory (rootMoves decode)
open SecondMeetingBinding (Site)
open GroupedReferenceProjection (charge)

/-- When the producing interactions locate a newborn of the given source
    operand, the result is independent of how that history was scheduled.
    The witness for the missing off-diagonal wire is read at the source. -/
theorem newborn_by_origin {A : Placement}
    (pre : Steps (RefStep FrontCopyFanHistory.compareRequests) k (refInit A RepeatedSource.source) r)
    (origin : FrozenFanContact.locate r p n = some (sourceSite use)) :
    (∀ i j, (sourceSite use).cell (FiniteSourceHistory.initial RepeatedSource.source) i j =
      some (if i = j then [(sourceSite use).wire i] else [])) ∧
    (∀ i j call, RepeatedOperandInterval.cell r p n i j = some
      [(Lineage.inserted (RepeatedBinderHistory.positive i) (RepeatedBinderHistory.negative use),
        Lineage.inserted (RepeatedBinderHistory.positive call) RepeatedBinderHistory.xBinder)] ↔
          i = j ∧ call = i) ∧
    (∀ d, PreservesBinding (BindingChoice.binding ((sourceSite use).cell
      (FiniteSourceHistory.initial RepeatedSource.source))) d ↔ d = true) ∧
    ∀ observers rem, NestedSpreadReplay.Crosses r p n true
      (fun _ => PublicPrefixReplay.reference observers rem) := by
  have closed : RepeatedSource.source.Closed :=
    (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
  have diag := RepeatedEarlyMeetings.diagonal (w := fun i _ => (sourceSite use).wire i)
    (fun i j => by simpa using source_cells use i j)
  refine ⟨source_cells use,RepeatedOperandInterval.owner_at_origin origin,diag.2,fun observers rem => ?_⟩
  apply PublicPrefixReplay.cross_frozen observers rem closed pre (moves := [])
  simp only [FrozenFanContact.query,origin,RefState.source_of_steps closed pre,FiniteSourceHistory.run]
  exact (BindingChoice.select_eq_some_iff ..).mpr diag

private abbrev pairing (c : Charge) := c.commit.bind Action.pairing

private theorem quiet_of_empty (h : cs.filterMap pairing = []) : NoMeeting cs := by
  intro c mem
  cases hit : pairing c with
  | none => exact hit
  | some b =>
    have found : b ∈ cs.filterMap pairing := List.mem_filterMap.mpr ⟨c,mem,hit⟩
    simp [h] at found

/-- Split the actual trace at its only fan/fan interaction. The labels tell
    us where to split, without supplying the pairing bit at that step. -/
private theorem split_one {E : α → Charge → α → Prop} (path : Trace E cs s v)
    (one : (cs.filterMap pairing).length = 1) :
    ∃ ls c rs q u, cs = ls ++ c :: rs ∧ Trace E ls s q ∧ NoMeeting ls ∧
      E q c u ∧ (pairing c).isSome = true ∧ Trace E rs u v ∧ NoMeeting rs := by
  induction path with
  | nil => simp at one
  | @cons s c u cs v edge tail ih =>
    cases hit : pairing c with
    | none =>
      obtain ⟨ls,d,rs,q,w,eq,prior,off,fire,fan,post,quiet⟩ := ih (by simpa [hit] using one)
      refine ⟨c :: ls,d,rs,q,w,congrArg (c :: ·) eq,.cons edge prior,?_,fire,fan,post,quiet⟩
      intro a mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact hit
      · exact off a later
    | some b =>
      have empty : cs.filterMap pairing = [] := by simpa [hit] using one
      exact ⟨[],c,cs,s,u,rfl,.nil,quiet_of_empty (cs := []) rfl,edge,by simp [hit],tail,quiet_of_empty empty⟩

/-- Submit one whole finite graph-quotient trace after the first COMM. Its
    sole fan charge can occur anywhere. Decode its four cells in one legal
    root substitution, check its real charge, and replay to the very same
    observation point for every completion of the public source oracle. -/
theorem finite_prefix (alt : Bool)
    (path : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FirstCommSeed.raw alt)) v)
    (one : (cs.filterMap (fun c => c.commit.bind Action.pairing)).length = 1) :
    ∃ g fs f hs endpoint, ∃ site : Site,
      let r := RepeatedNextMeeting.afterDelay alt g fs
      cs = (fs ++ f :: hs).map charge ∧
      RepeatedScheduledOrigin.locate r f.positiveId f.negativeId = some site ∧
      f.action.pairing = some true ∧
      (∀ i j, ((site.probe rootMoves r f.positiveId f.negativeId i j).bind
        (List.mapM (RepeatedJointHistory.decode site i))) = some (if i = j then [wire site i] else [])) ∧
      (∀ d, PreservesBinding (BindingChoice.binding
        (fun i j => (site.probe rootMoves r f.positiveId f.negativeId i j).bind
          (List.mapM (RepeatedJointHistory.decode site i)))) d ↔ f.action.pairing = some d) ∧
      (∀ observers rem, Trace (RefFire (PublicPrefixReplay.reference observers rem))
        ((FirstCommSeed.state alt).past.reverse ++ (fs ++ f :: hs)) RepeatedTrace.initial endpoint) ∧
      (∀ fuel, FirstCommReadback.atFuel endpoint fuel = GroupedKeyedObservation.atFuel v fuel) ∧
      ∀ term, RetainedRoot.physical v term ↔ (IntervalRoot.reference FirstCommReadback.keyAt).denotes endpoint term := by
  obtain ⟨ls,c,rs,q,u,split,pre,before,fire,fan,post,after_⟩ := split_one path one
  obtain ⟨g,fs,f,site,_,left,atPair,loc,bit,source,tail⟩ :=
    RepeatedJointHistory.scheduled alt pre before fire fan
  obtain ⟨hs,endpoint,right,replay,reads,root⟩ := tail post after_
  have seen : RepeatedHistoryExtension.RowsSeen site (fun _ => rootMoves) :=
    RepeatedJointHistory.root_seen site
  obtain ⟨_,cells⟩ := source _ _ seen seen
  have ann : f.action.pairing = some true := by simpa [atPair,charge] using bit
  let r := RepeatedNextMeeting.afterDelay alt g fs
  let observed := fun i j => (site.probe rootMoves r f.positiveId f.negativeId i j).bind
    (List.mapM (RepeatedJointHistory.decode site i))
  have decoded (i j : Bool) : observed i j = some (if i = j then [wire site i] else []) := by
    unfold observed r
    rw [cells i j,RepeatedHistoryExtension.table,RepeatedHistoryExtension.cell_value
      (seen i).choose_spec (seen j).choose_spec]
    cases i <;> cases j <;> rfl
  have diag := RepeatedEarlyMeetings.diagonal (q := observed) (w := fun i _ => wire site i)
    (fun i j => by simpa using decoded i j)
  refine ⟨g,fs,f,hs,endpoint,site,by simp [split,left,atPair,right],loc,ann,decoded,?_,replay,reads,root⟩
  intro d
  rw [diag.2 d,ann]
  simp [eq_comm]

end S8S10.PortOrigin.RepeatedNextContact
