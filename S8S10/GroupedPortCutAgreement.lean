import S8S10.ActualPortAllPlacements
import S8S10.HistoricalPortReports
import S8S10.PartialFamilyMeeting

namespace S8S10.PortOrigin.GroupedPortCutAgreement

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (initial run)
open PortHistory (Decoder Window Table Plan History sourceRead)
open LampingReferenceFactor (GraphFor)
open CofinalPortResiduals (Cut Replay)
open LampingPortContinuation (script)
open LampingPortContinuation renaming start → sourceLabel

/-- Recheck a historical window on the specified physical graph. Surviving
    variables use their actual residual loops. An erased variable uses its
    original binding loop and the copy history at this particular cut. -/
noncomputable def readWindow (g : GraphFor t) (c : Cut t)
    {x : Lamping.Lambda.ParallelHistory (sourceLabel t).erase dst} (r : Replay c x) (w : Window) : Table :=
  w.graph (AddressWireTransport.atAddress c.term (HistoricalPortReports.binding c (script r.tail) g)) t c.term

private theorem readWindow_eq (ct : t.Closed) {x : Lamping.Lambda.ParallelHistory (sourceLabel t).erase a.erase}
    (projected : Lamping.AG.LabelledGraphProjection (LampingReferenceFactor.initial t) g (.inl ()) ss
      (sourceLabel t) a x) (c : Cut t) (r : Replay c x) (w : Window) :
    readWindow g c r w = w.source t c.term := by
  obtain ⟨u,legal,encoded⟩ := LampingProjection.replay_history (s := c.term) r.tail.derivation.valid rfl
  have closed : Lamping.Lambda.Closed (sourceLabel t).erase := by
    simpa only [sourceLabel,Lamping.Lambda.Labelled.erase_initLabels] using (LampingProjection.index_scoped t 0).mpr ct
  have matching := (LampingRelativePortReplay.domain closed projected).matching
  rw [readWindow,HistoricalPortReports.at_cut ct c legal (encoded.symm ▸ matching)]
  exact w.same (fun _ _ => Iff.rfl)

/-- Reconstruct the successive native port constraints. At each visit the
    caller can use any permutation factorization of the *same* projected
    graph history through that visit's source cut. -/
inductive Rechecked {t : Term} (g : GraphFor t) {dst : Lamping.Lambda.Term}
    (x : Lamping.Lambda.ParallelHistory (sourceLabel t).erase dst) :
    {q : Plan} → {xs : List Addr} → {s : Marked} → History t q xs s → Table → Prop where
  | first {ps s} (w : Window) (legal : run (initial t) ps = some s) (r : Replay ⟨ps,s,legal⟩ x) :
      Rechecked g x (.start w legal) (readWindow g ⟨ps,s,legal⟩ r w)
  | next {q ps s ds u h prior} (old : @Rechecked t g dst x q ps s h prior) (side : Bool) (w : Window)
      (legal : run s ds = some u) (r : Replay ⟨ps ++ ds,u,(h.cross side w legal).legal⟩ x) :
      Rechecked g x (h.cross side w legal)
        (prior.extend (readWindow g ⟨ps ++ ds,u,(h.cross side w legal).legal⟩ r w) s side)

theorem Rechecked.exact (ct : t.Closed) {a : Lamping.Lambda.Labelled.LTerm}
    {x : Lamping.Lambda.ParallelHistory (sourceLabel t).erase a.erase}
    (projected : Lamping.AG.LabelledGraphProjection (LampingReferenceFactor.initial t) g (.inl ()) ss
      (sourceLabel t) a x) (check : Rechecked g x h tab) : tab = h.read (sourceRead t) := by
  induction check with
  | first w legal r => exact readWindow_eq ct projected _ r w
  | next old side w legal r ih => rw [ih,readWindow_eq ct projected]; rfl

private def cuts (h : History t q xs s) : List (Cut t) :=
  match h with
  | .start _ leg => [⟨_,_,leg⟩]
  | .cross old side w leg => ⟨_,_,(old.cross side w leg).legal⟩ :: cuts old

private theorem read_cuts (h : History t q xs s) (g : GraphFor t)
    {x : Lamping.Lambda.ParallelHistory (sourceLabel t).erase dst}
    (covers : ∀ c ∈ cuts h, Nonempty (Replay c x)) : ∃ tab, Rechecked g x h tab := by
  induction h with
  | start w leg =>
    obtain ⟨r⟩ := covers _ List.mem_cons_self
    exact ⟨_,.first w leg r⟩
  | cross old side w leg ih =>
    obtain ⟨prior,seen⟩ := ih (fun c mem => covers c (.tail _ mem))
    obtain ⟨r⟩ := covers _ List.mem_cons_self
    exact ⟨_,.next seen side w leg r⟩

/-- A complete table or a partially exposed positive cell is read with the
    actual decoded producer plan and its original ordered intersections. -/
def ReportAt (D : Decoder) (t : Term) (input : Net Tag) (k : ProducerBindingTransport.Key)
    (g : GraphFor t) {dst : Lamping.Lambda.Term} (x : Lamping.Lambda.ParallelHistory (sourceLabel t).erase dst)
    (ps : List Addr) (w : FanJointWitness.Cells) : Prop :=
  ∃ q s, D input k = some q ∧ ∃ (h : History t q ps s) (tab : Table), Rechecked g x h tab ∧ tab.Emits w

theorem ReportAt.source (ct : t.Closed) {a : Lamping.Lambda.Labelled.LTerm}
    {x : Lamping.Lambda.ParallelHistory (sourceLabel t).erase a.erase}
    (projected : Lamping.AG.LabelledGraphProjection (LampingReferenceFactor.initial t) g (.inl ()) ss
      (sourceLabel t) a x) (hit : ReportAt D t input k g x ps w) : PortHistorySelection.raw D t input k ps w := by
  obtain ⟨q,s,key,h,tab,seen,emits⟩ := hit
  exact ⟨q,s,key,h,(seen.exact ct projected) ▸ emits⟩

abbrev Query := List Addr × FanJointWitness.Cells

private theorem collect (D : Decoder) (ct : t.Closed) (queries : List Query)
    (given : ∀ e ∈ queries, PortHistorySelection.raw D t input k e.1 e.2) :
    ∃ cs : List (Cut t), ∀ {g ss a} {x : Lamping.Lambda.ParallelHistory (sourceLabel t).erase a.erase},
      Lamping.AG.LabelledGraphProjection (LampingReferenceFactor.initial t) g (.inl ()) ss (sourceLabel t) a x →
      (∀ c ∈ cs, Nonempty (Replay c x)) → ∀ e ∈ queries, ReportAt D t input k g x e.1 e.2 := by
  induction queries with
  | nil => exact ⟨[],fun _ _ e mem => (List.not_mem_nil mem).elim⟩
  | cons e rest ih =>
    obtain ⟨q,s,name,h,emits⟩ := given e (.head _)
    obtain ⟨cs,tail⟩ := ih (fun other mem => given other (.tail _ mem))
    refine ⟨cuts h ++ cs,?_⟩
    intro g ss a x projected covers other member
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨tab,seen⟩ := read_cuts h g (fun c mem => covers c (List.mem_append_left _ mem))
      exact ⟨q,s,name,h,tab,seen,(seen.exact ct projected).symm ▸ emits⟩
    · exact tail projected (fun c mem => covers c (List.mem_append_right _ mem)) other later

/-- Finite reports from independent ordinary beta scripts at one producer
    key can all be rechecked after any existing Lamping prefix. Every later
    actual graph admits one common projection for all their windows. The
    individual source cuts may lie strictly inside a family development. -/
theorem common_reports (D : Decoder) (ct : t.Closed) (queries : List Query) :
    (∀ e ∈ queries, PortHistorySelection.raw D t input k e.1 e.2) ↔
    ∀ {g ss}, Lamping.AG.GraphTrace (LampingReferenceFactor.initial t) g ss →
      ∃ (joined : GraphFor t) (ds : List Lamping.AG.Schema), Lamping.AG.GraphTrace g joined ds ∧
        ∀ {z ts}, Lamping.AG.GraphTrace joined z ts → ∃ a x,
          Lamping.AG.LabelledGraphProjection (LampingReferenceFactor.initial t) z (.inl ()) ((ss ++ ds) ++ ts)
            (sourceLabel t) a x ∧ ∀ e ∈ queries, ReportAt D t input k z x e.1 e.2 := by
  constructor
  · intro given g ss pre
    obtain ⟨cs,cover⟩ := collect D ct queries given
    obtain ⟨joined,ds,go,_,remaining⟩ := CofinalPortResiduals.common ct pre cs
    refine ⟨joined,ds,go,?_⟩
    intro z ts last
    obtain ⟨a,x,projected,factors⟩ := remaining last
    exact ⟨a,x,projected,cover projected factors⟩
  · intro all_ e mem
    obtain ⟨g,ds,go,remaining⟩ := all_ (Lamping.AG.GraphTrace.refl (LampingReferenceFactor.initial t))
    obtain ⟨a,x,projected,seen⟩ := remaining (Lamping.AG.GraphTrace.refl g)
    exact (seen e mem).source ct projected

/-- All listed reports can be reconstructed from one projection extending
    the particular graph prefix chosen by the checker. -/
def Together (D : Decoder) (input : Net Tag) (k : ProducerBindingTransport.Key)
    (_pre : Lamping.AG.GraphTrace (LampingReferenceFactor.initial t) g ss) (queries : List Query) : Prop :=
  ∃ (z : GraphFor t) (ds : List Lamping.AG.Schema) (a : Lamping.Lambda.Labelled.LTerm)
    (x : Lamping.Lambda.ParallelHistory (sourceLabel t).erase a.erase),
    Lamping.AG.GraphTrace g z ds ∧ Lamping.AG.LabelledGraphProjection (LampingReferenceFactor.initial t) z
      (.inl ()) (ss ++ ds) (sourceLabel t) a x ∧ ∀ e ∈ queries, ReportAt D t input k z x e.1 e.2

theorem together_iff (D : Decoder) (ct : t.Closed)
    (pre : Lamping.AG.GraphTrace (LampingReferenceFactor.initial t) g ss) (queries : List Query) :
    Together D input k pre queries ↔ ∀ e ∈ queries, PortHistorySelection.raw D t input k e.1 e.2 := by
  constructor
  · rintro ⟨z,ds,a,x,go,projected,seen⟩ e mem
    exact (seen e mem).source ct projected
  · intro given
    obtain ⟨z,ds,go,remaining⟩ := (common_reports D ct queries).mp given pre
    obtain ⟨a,x,projected,seen⟩ := remaining (Lamping.AG.GraphTrace.refl z)
    exact ⟨z,ds,a,x,go,by simpa only [List.append_nil] using projected,seen⟩

/-- Test the anchor table on the chosen graph prefix. For ANN, an adverse
    partial report counts even if its other three cells cannot be read.
    Such a report can be tested together with the very same anchor. -/
def ConfirmedAfter (D : Decoder) (input : Net Tag) (k : ProducerBindingTransport.Key)
    (pre : Lamping.AG.GraphTrace (LampingReferenceFactor.initial t) g ss) (d : Bool) : Prop :=
  ∃ anchor : Query, BindingChoice.select anchor.2 = some d ∧ Together D input k pre [anchor] ∧
    (d = true → ∀ (other : Query) i j, i ≠ j → BindingChoice.binding other.2 i j →
      ¬ Together D input k pre [anchor,other])

private theorem confirmed_iff (D : Decoder) (ct : t.Closed)
    (pre : Lamping.AG.GraphTrace (LampingReferenceFactor.initial t) g ss) :
    SourceReportSchedules.Selects (PositiveReportSupport.confirmed (PortHistorySelection.raw D)) t input k d ↔
      ConfirmedAfter D input k pre d := by
  have one (e : Query) : Together D input k pre [e] ↔ PortHistorySelection.raw D t input k e.1 e.2 := by
    simpa using (together_iff D ct pre [e] (input := input) (k := k))
  have both (e f : Query) : Together D input k pre [e,f] ↔
      PortHistorySelection.raw D t input k e.1 e.2 ∧ PortHistorySelection.raw D t input k f.1 f.2 := by
    simpa using (together_iff D ct pre [e,f] (input := input) (k := k))
  constructor
  · rintro ⟨ps,w,⟨reported,contains⟩,chosen⟩
    refine ⟨(ps,w),chosen,(one _).mpr reported,?_⟩
    rintro rfl other i j ne cross same
    have seen := contains _ _ ((both _ other).mp same).2 i j cross
    have fits := (((BindingChoice.select_eq_some_iff ..).mp chosen).2 true).mpr rfl
    exact ne (by simpa only [Patch.supports_ann,beq_iff_eq] using (fits i j).mpr seen)
  · rintro ⟨anchor,pick,positive,excludes⟩
    have here := (one anchor).mp positive
    cases d with
    | false => exact PositiveReportSupport.comm_iff.mpr ⟨_,_,here,pick⟩
    | true =>
      apply PositiveReportSupport.ann_iff.mpr
      refine ⟨⟨_,_,here,pick⟩,?_⟩
      rintro ⟨ys,z,report,i,j,ne,cross⟩
      exact excludes rfl (ys,z) i j ne cross ((both anchor (ys,z)).mpr ⟨here,report⟩)

/-- At a live native pair, source confirmation is equivalent to the test
    on continuations of any fixed graph prefix. The quantified key must
    come from those two native producers. No normalization is required. -/
theorem confirmed_at_pair (D : Decoder) (c : SourceDecisionView.Site R ReachableSourceReference.closedInputs) {g : GraphFor c.term}
    (pre : Lamping.AG.GraphTrace (LampingReferenceFactor.initial c.term) g ss) (d : Bool) :
    SourceTableSemantics.Justifies (CompleteKeyReference.reader (CompleteKeyReference.lift
      (PositiveReportSupport.confirmed (PortHistorySelection.raw D)))) c.term c.state c.positive c.negative d ↔
    ∃ k, ProducerBindingTransport.key c.state c.positive c.negative = some k ∧ ConfirmedAfter D c.state.initialNet k pre d := by
  let reader := PositiveReportSupport.confirmed (PortHistorySelection.raw D)
  obtain ⟨full,named⟩ := CompleteKeyReference.names c
  have lift : SourceTableSemantics.Justifies (CompleteKeyReference.reader (CompleteKeyReference.lift reader))
      c.term c.state c.positive c.negative d ↔
      SourceTableSemantics.Justifies (SourceReportSchedules.reader reader) c.term c.state c.positive c.negative d :=
    exists_congr fun _ => exists_congr fun _ => and_congr_left fun _ => CompleteKeyReference.report_iff named
  rw [lift]
  cases old : ProducerBindingTransport.key c.state c.positive c.negative with
  | none => simp [SourceTableSemantics.Justifies,SourceReportSchedules.reader,old]
  | some k =>
    rw [SharedInputGraphSpec.named _ old]
    simpa only [Option.some.injEq,exists_eq_left'] using (confirmed_iff D c.allowed pre (input := c.state.initialNet) (k := k) (d := d))

open PartialFamilyMeeting (rows short long) in
/-- On (λx. x x) (I I) the two reports differ in their copy marks. Both
    can be rechecked together, even though the shorter source script cannot
    be the exact projection of a graph observation. -/
theorem half_round (pre : Lamping.AG.GraphTrace (LampingReferenceFactor.initial PartialFamilyPortCut.program) g ss) :
    Together PartialFamilyMeeting.D PartialFamilyMeeting.seed.net PartialFamilyMeeting.name pre
      [(PartialFamilyPortCut.cuts,rows short),(PartialFamilyPortCut.cuts ++ [[.arg]],rows long)] ∧
    rows short ≠ rows long ∧ BindingChoice.select (rows short) = some true ∧ BindingChoice.select (rows long) = some true ∧
    ∀ w, ¬ ActualPortReports.raw PartialFamilyMeeting.D PartialFamilyPortCut.program PartialFamilyMeeting.seed.net
      PartialFamilyMeeting.name PartialFamilyPortCut.cuts w := by
  refine ⟨(together_iff _ PartialFamilyPortCut.closed pre _).mpr ?_,PartialFamilyMeeting.later.2.2,
    PartialFamilyMeeting.earlier.2.1,PartialFamilyMeeting.later.2.1,PartialFamilyMeeting.earlier.2.2⟩
  simpa using And.intro PartialFamilyMeeting.earlier.1 (ActualPortReports.to_source PartialFamilyPortCut.closed PartialFamilyMeeting.later.1)

open GroupedSelfLive (src meeting pair closed)

private theorem lift_at_meeting (D : SourceReportSchedules.Reports) (b : Bool) :
    SourceTableSemantics.Justifies (CompleteKeyReference.reader (CompleteKeyReference.lift D)) src meeting 20 25 b ↔
      SourceReportSchedules.Selects D src GroupedSelfLive.start.net pair b := by
  have transfer : SourceTableSemantics.Justifies (SourceReportSchedules.reader D) src meeting 20 25 b ↔
      SourceTableSemantics.Justifies (CompleteKeyReference.reader (CompleteKeyReference.lift D)) src meeting 20 25 b :=
    CompleteKeyReference.compatible D (GroupedSelfLive.waiting D) b
  rw [← transfer,SharedInputGraphSpec.named D GroupedSelfLive.named,
    RefState.initialNet_of_steps (GroupedSelfLive.reached (fun _ _ _ => false))]
  rfl

/-- Both answers have genuine graph-backed reports at the very same waiting
    pair. The two source scripts differ by opening the remaining two gates. -/
theorem unfiltered_allows (d : Bool) : SourceTableSemantics.Justifies (CompleteKeyReference.reader
    (CompleteKeyReference.lift (GroupedLambdaSockets.reports GroupedSocketLamping.Graph))) src meeting 20 25 d :=
  (lift_at_meeting _ d).mpr ⟨_,_,GroupedSelfLive.graph_evidence d,GroupedSelfLive.choice d⟩

theorem unfiltered_no_contract (obs : ReferenceObservation) : ¬ CompleteKeySpecification.Contract
    (CompleteKeyReference.lift (GroupedLambdaSockets.reports GroupedSocketLamping.Graph)) obs := by
  intro contract
  let R := CompleteKeyReference.reader (CompleteKeyReference.lift (GroupedLambdaSockets.reports GroupedSocketLamping.Graph))
  let site : SourceDecisionView.Site R ReachableSourceReference.closedInputs :=
    ⟨GroupedSelfLive.place,src,closed,meeting.past.reverse,meeting,20,25,GroupedSelfLive.legal R,GroupedSelfLive.live⟩
  obtain ⟨d,only⟩ := contract.choices site
  exact Bool.noConfusion (((only false).mp (unfiltered_allows false)).symm.trans ((only true).mp (unfiltered_allows true)))

theorem actual_four : ∃ w, ActualPortAllPlacements.extra src GroupedSelfLive.start.net pair (GroupedSelfLive.script false) w ∧
    ∀ i j, (w i j).map List.length = some 1 := by
  let q := Plan.start (.body GroupedSelfLive.tickets)
  have decoded : ActualPortAllPlacements.decoder GroupedSelfLive.start.net pair = some q := by rfl
  obtain ⟨snapshot⟩ := ActualPortAllPlacements.snapshots.2
  refine ⟨_,snapshot.report decoded,?_⟩
  intro i j
  cases i <;> cases j <;> decide +kernel

/-- A positive observation on the actual mixed graph supplies COMM. All
    four occupied cells, including the two cross bindings, come from that
    graph. Confirmation then excludes ANN even at this original prefix. -/
theorem actual_choice (d : Bool) : SourceTableSemantics.Justifies (CompleteKeyReference.reader
    (CompleteKeyReference.lift ActualPortAllPlacements.meaning)) src meeting 20 25 d ↔ d = false := by
  obtain ⟨w,rows,cells⟩ := actual_four
  have full (i j : Bool) : (w i j).isSome = true ∧ BindingChoice.binding w i j := by
    have size := cells i j
    cases hit : w i j with
    | none => simp [hit] at size
    | some ws => cases ws <;> simp_all [BindingChoice.binding]
  have allFour := BindingChoice.select_by_occupancy false (fun i j => (full i j).1)
    (fun i j => ⟨fun _ => Patch.supports_comm i j,fun _ => (full i j).2⟩)
  have comm : SourceReportSchedules.Selects ActualPortAllPlacements.meaning src GroupedSelfLive.start.net pair false :=
    PositiveReportSupport.comm_iff.mpr ⟨_,_,.inr rows,allFour⟩
  rw [lift_at_meeting]
  exact ⟨fun chosen => PositiveReportSupport.consistent _ chosen comm,fun eq => eq ▸ comm⟩

end S8S10.PortOrigin.GroupedPortCutAgreement
