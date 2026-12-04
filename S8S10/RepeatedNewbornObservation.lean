import S8S10.RepeatedPostCommSource
import S8S10.PublicPrefixReplay
import S8S10.LexicalSubterm
import S8S10.SourceHistoryPrefix

namespace S8S10.PortOrigin.RepeatedNewbornObservation

open RepeatedBinderHistory (Exposes expected)
open RepeatedNewbornCrossing (outputUse)
open SecondMeetingBinding (Site)
open RepeatedNextMeeting (afterDelay)

/-- At the actual scheduled pair, recover the variable position from the
    first COMM's positive output before looking up either auxiliary mark. -/
def table (alt : Bool) (r : RefState) (f : Frame) (moves : List Source.Addr) (i j : Bool) :
    Option (List RepeatedBinderHistory.Wire) := do
  let use ← outputUse alt f.positiveId
  (Site.grid use).probe moves r f.positiveId f.negativeId i j

def Observed (alt : Bool) (r : RefState) (f : Frame) : Prop :=
  ∀ use, outputUse alt f.positiveId = some use → ∀ moves, Exposes moves → ∀ i j,
    table alt r f moves i j = some (if i == j then [expected i use] else [])

/-- Identify the event from the physical schedule. The lookup returns none
    at the pending I pair. The same reference endpoint supports both root
    observations and the entire charged replay for each finite continuation. -/
theorem scheduled (alt : Bool)
    (delay : Schedule.Trace (Fire FrontCopyMachine.machine) cs (graphOf (FirstCommSeed.raw alt)) q)
    (quiet : FirstCommPhysicalPrefixes.NoMeeting cs) (fire : Fire FrontCopyMachine.machine q c u)
    (fan : (c.commit.bind Action.pairing).isSome = true) :
    ∃ g fs f, graphOf g = q ∧ cs = fs.map GroupedReferenceProjection.charge ∧
      c = GroupedReferenceProjection.charge f ∧ Observed alt (afterDelay alt g fs) f ∧
      c.commit.bind Action.pairing = some true ∧
      ∀ {ds v}, Schedule.Trace (Fire FrontCopyMachine.machine) ds u v → FirstCommPhysicalPrefixes.NoMeeting ds →
        ∃ hs r, ds = hs.map GroupedReferenceProjection.charge ∧
          Schedule.Trace HistoryOracle.VerifiedFire ((FirstCommSeed.state alt).past.reverse ++ (fs ++ f :: hs))
            RepeatedTrace.initial r ∧
          (∀ k, FirstCommReadback.atFuel r k = GroupedKeyedObservation.atFuel v k) ∧
          ∀ t, RetainedRoot.physical v t ↔ (IntervalRoot.reference FirstCommReadback.keyAt).denotes r t := by
  obtain ⟨ann,g,fs,f,s,here,paid,cost,position,_,cells,_,all⟩ :=
    RepeatedPostCommSource.all_continuations alt delay quiet fire fan
  refine ⟨g,fs,f,here,paid,cost,?_,ann,?_⟩
  · intro use hit moves seen i j
    have pin := (congrArg (outputUse alt) (Prod.mk.inj position).1).trans (RepeatedNewbornCrossing.output_at alt s)
    cases s with
    | outerIdentity => simp [pin] at hit
    | grid b =>
      obtain rfl : b = use := Option.some.inj (pin.symm.trans hit)
      simpa [table,hit] using (cells moves seen).1 i j
  · intro ds v run off
    obtain ⟨h,hs,_,charges,_,path,fuel,root⟩ := all run off
    exact ⟨hs,_,charges,path,fuel,root⟩

/-- Two scheduler-selected newborns correspond precisely when their four
    ordered source-wire lists agree. The reverse implication uses the
    occurrence in a diagonal witness, so ANN alone cannot identify a site. -/
theorem same_output_iff (left : Observed a r f) (right : Observed b s h)
    (lp : outputUse a f.positiveId = some x) (rp : outputUse b h.positiveId = some y)
    (lm : Exposes moves) (rm : Exposes other) :
    x = y ↔ table a r f moves = table b s h other := by
  constructor
  · rintro rfl
    funext i j
    rw [left _ lp _ lm,right _ rp _ rm]
  · intro same
    have diag := congrFun (congrFun same false) false
    rw [left _ lp _ lm,right _ rp _ rm] at diag
    cases x <;> cases y <;> first | rfl | contradiction

/-- Test one physical cell against the lexical binder in a separately
    developed copy of the source. The first address in each decoded word
    records the dynamic call, the second the original variable or lambda. -/
theorem cell_iff_owner (obs : Observed alt r f) (pin : outputUse alt f.positiveId = some use)
    (left : Exposes moves) (right : Exposes other) (i j : Bool) :
    ∃ a b, RepeatedBinderHistory.window moves (RepeatedBinderHistory.positive i) = some a ∧
      RepeatedBinderHistory.window other (RepeatedBinderHistory.positive j) = some b ∧
      Source.binderAt b.term.erase (expected j use).occurrence = some (expected j use).binder ∧
      SourceEventOrigins.read RepeatedSource.initial b.term (expected j use).occurrence =
        some [RepeatedSource.siteF j,RepeatedSource.siteX use] ∧
      SourceEventOrigins.read RepeatedSource.initial b.term (expected j use).binder =
        some [RepeatedSource.siteF j,RepeatedBinderHistory.xBinder.origin] ∧
      (table alt r f moves i j = some [expected j use] ↔
        RepeatedSource.markAt a.term [] = RepeatedSource.markAt b.term (expected j use).binder) := by
  obtain ⟨a,b,ha,hb,_,bound,owner⟩ := RepeatedNewbornCrossing.owner_iff left right use i j
  obtain ⟨occ,lam⟩ := RepeatedNewbornCrossing.source_parents hb use
  refine ⟨a,b,ha,hb,bound,occ,lam,?_⟩
  rw [owner,obs use pin moves left]
  cases i <;> cases j <;> simp

/-- A window selected by this source script and a whole prefix state that
    still contains the exact marked subterm at the recorded address. -/
structure SavedAt (moves : List Source.Addr) (call : Bool) where
  window : RepeatedBinderHistory.Window
  term : Development.Marked
  pre : List Source.Addr
  rest : List Source.Addr
  found : RepeatedBinderHistory.window moves (RepeatedBinderHistory.positive call) = some window
  split : moves = pre ++ rest
  ran : FiniteSourceHistory.run RepeatedSource.initial pre = some term
  sub : RepeatedLocalHistory.subtree term window.atPath = some window.term

theorem saved_exists (seen : Exposes moves) (call : Bool) : Nonempty (SavedAt moves call) := by
  obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp (seen call)
  obtain ⟨pre,cut,post,_,s,_,split,before,step,_,_,shell⟩ := RepeatedBinderHistory.window_event hit
  exact ⟨⟨w,s,pre ++ [cut],post,hit,by simpa using split,
    by simp [FiniteSourceHistory.run_append,before,FiniteSourceHistory.run,step],
    (RepeatedBinderHistory.shell_at_path shell).1⟩⟩

/-- Resolve the column variable in its whole source state and compare the
    resulting owner with the row lambda in an independently developed state. -/
def SharesOwner (a : SavedAt moves i) (b : SavedAt other j) (use : Bool) : Prop :=
  let occurrence := b.window.atPath ++ (expected j use).occurrence
  (RepeatedSource.markAt b.term occurrence).map Development.Mark.origin = some (RepeatedSource.siteX use) ∧
  ∃ owner mark, Source.binderAt b.term.erase occurrence = some owner ∧
    RepeatedSource.markAt a.term a.window.atPath = some mark ∧ RepeatedSource.markAt b.term owner = some mark

theorem sharesOwner_iff (left : Exposes moves) (right : Exposes other)
    (a : SavedAt moves i) (b : SavedAt other j) (use : Bool) : SharesOwner a b use ↔ i = j := by
  obtain ⟨w,z,ha,hb,var,lex,matchOwner⟩ := RepeatedNewbornCrossing.owner_iff left right use i j
  obtain rfl : w = a.window := Option.some.inj (ha.symm.trans a.found)
  obtain rfl : z = b.window := Option.some.inj (hb.symm.trans b.found)
  have row := (DynamicBinderPorts.under a.sub []).trans (RepeatedBinderHistory.window_marks a.found use).1
  simp only [List.append_nil] at row
  have owner := (RepeatedBinderHistory.window_marks b.found use).1
  obtain ⟨bound,variableMark,mark⟩ := LexicalSubterm.marked_under b.sub lex var owner
  change (RepeatedSource.markAt a.window.term [] = RepeatedSource.markAt b.window.term [] ↔ i = j) at matchOwner
  rw [(RepeatedBinderHistory.window_marks a.found use).1,owner] at matchOwner
  constructor
  · rintro ⟨_,owner',tag,hit,hr,hc⟩
    cases Option.some.inj (bound.symm.trans hit)
    exact matchOwner.mp (row.symm.trans (hr.trans (hc.symm.trans mark)))
  · intro same
    exact ⟨by rw [variableMark]; rfl,_,_,bound,row,mark.trans (matchOwner.mpr same).symm⟩

/-- Four separate whole-source queries. An occupied route needs a positive
    lexical witness on both sides, even when absolute addresses differ. -/
def wholeBinding (moves other : List Source.Addr) (use i j : Bool) : Prop :=
  ∃ (a : SavedAt moves i) (b : SavedAt other j), SharesOwner a b use

theorem wholeBinding_iff (left : Exposes moves) (right : Exposes other) (use i j : Bool) :
    wholeBinding moves other use i j ↔ i = j := by
  constructor
  · rintro ⟨a,b,h⟩
    exact (sharesOwner_iff left right a b use).mp h
  · intro same
    obtain ⟨a⟩ := saved_exists left i
    obtain ⟨b⟩ := saved_exists right j
    exact ⟨a,b,(sharesOwner_iff left right a b use).mpr same⟩

theorem whole_choice (left : Exposes moves) (right : Exposes other) (use d : Bool) :
    PreservesBinding (wholeBinding moves other use) d ↔ d = true := by
  cases d with
  | true => simp [PreservesBinding,Patch.supports_ann,wholeBinding_iff left right]
  | false =>
    constructor
    · intro h
      have wrong := (h false true).mp (Patch.supports_comm false true)
      cases (wholeBinding_iff left right use false true).mp wrong
    · intro h; cases h

/-- Select the next physical fan by its charge alone. For a newborn the
    producing pin chooses the static use, while two arbitrary exposing source
    scripts determine the binding. All continuations start at that successor. -/
theorem scheduled_owners (alt : Bool)
    (delay : Schedule.Trace (Fire FrontCopyMachine.machine) cs (graphOf (FirstCommSeed.raw alt)) q)
    (quiet : FirstCommPhysicalPrefixes.NoMeeting cs) (fire : Fire FrontCopyMachine.machine q c u)
    (fan : (c.commit.bind Action.pairing).isSome = true) :
    ∃ g fs f, graphOf g = q ∧ cs = fs.map GroupedReferenceProjection.charge ∧
      c = GroupedReferenceProjection.charge f ∧
      (∀ use, outputUse alt f.positiveId = some use → ∀ xs ys, Exposes xs → Exposes ys →
        (∀ i j, (table alt (afterDelay alt g fs) f xs i j).any (!·.isEmpty) = true ↔
          wholeBinding xs ys use i j) ∧
        ∀ d, PreservesBinding (wholeBinding xs ys use) d ↔ c.commit.bind Action.pairing = some d) ∧
      ∀ {ds v}, Schedule.Trace (Fire FrontCopyMachine.machine) ds u v → FirstCommPhysicalPrefixes.NoMeeting ds →
        ∃ hs r, ds = hs.map GroupedReferenceProjection.charge ∧
          Schedule.Trace HistoryOracle.VerifiedFire ((FirstCommSeed.state alt).past.reverse ++ (fs ++ f :: hs))
            RepeatedTrace.initial r ∧
          (∀ k, FirstCommReadback.atFuel r k = GroupedKeyedObservation.atFuel v k) ∧
          ∀ t, RetainedRoot.physical v t ↔ (IntervalRoot.reference FirstCommReadback.keyAt).denotes r t := by
  obtain ⟨g,fs,f,here,paid,cost,obs,ann,tail⟩ := scheduled alt delay quiet fire fan
  refine ⟨g,fs,f,here,paid,cost,?_,tail⟩
  intro use pin xs ys sx sy
  constructor
  · intro i j
    rw [obs use pin xs sx i j,wholeBinding_iff sx sy]
    cases i <;> cases j <;> simp
  · intro d
    rw [whole_choice sx sy,ann]
    cases d <;> decide

/-- The two native output choices locate a particular operand of x x. The
    outer fork distinguishes calls of f, the inner fork distinguishes uses of x. -/
def sourceSite (use : Bool) : FrozenFanContact.Site :=
  let x := RepeatedBinderHistory.xBinder
  ⟨x,⟨RepeatedBinderPorts.fBinder,⟨RepeatedBinderHistory.positive false,RepeatedBinderHistory.positive true⟩⟩,
    ⟨x,⟨RepeatedBinderHistory.negative false,RepeatedBinderHistory.negative true⟩⟩,
    ⟨x.origin ++ [.body],[]⟩,use,use⟩

/-- Compute the lexical wires at the marked root substitution independently
    of the schedule or any physical fan records. -/
theorem source_cells (use i j : Bool) :
    (sourceSite use).cell (FiniteSourceHistory.initial RepeatedSource.source) i j =
      some (if i = j then [(sourceSite use).wire i] else []) := by
  have defined : ((sourceSite use).cell (FiniteSourceHistory.initial RepeatedSource.source) i j).isSome = true := by
    cases use <;> cases i <;> cases j <;> decide +kernel
  obtain ⟨ws,h⟩ := Option.isSome_iff_exists.mp defined
  exact h.trans (congrArg some (FrozenFanContact.cell_value h))

private theorem seed_locate (alt use : Bool) :
    FrozenFanContact.locate (FirstCommSeed.state alt) ((Site.grid use).pos alt) ((Site.grid use).neg alt) =
      some (sourceSite use) := by cases alt <;> cases use <;> decide +kernel

/-- Recover the two real producer trees after an arbitrary delay which leaves
    this pair waiting. Firing the other newborn first is permitted. With no
    preliminary source reductions the root substitution already exhibits all
    four cells. Different calls have different marked copies of the same λx. -/
theorem delayed_grid (alt use : Bool)
    (path : Schedule.Trace (RefFire o) fs (FirstCommSeed.state alt) r)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ ((Site.grid use).pos alt,(Site.grid use).neg alt)) :
    let p := (Site.grid use).pos alt
    let n := (Site.grid use).neg alt
    FrozenFanContact.locate r p n = some (sourceSite use) ∧
    FrozenFanContact.query r p n [] = some true ∧
    ∀ i j, (sourceSite use).cell (FiniteSourceHistory.initial RepeatedSource.source) i j =
      some (if i = j then [(Lineage.inserted (RepeatedBinderHistory.positive i) (RepeatedBinderHistory.negative use),
        Lineage.inserted (RepeatedBinderHistory.positive i) RepeatedBinderHistory.xBinder)] else []) := by
  have pre := HistoryOracle.replay_verified (HistoryOracle.RepeatedBinderRuns.ninth_comm alt).2.2 (fun _ _ _ => false)
  have same := FrozenFanContact.delay path skip (reference_wellFormed pre RepeatedTrace.wellFormed.1)
    (SecondMeetingBinding.immediate alt (.grid use)).active
  have located := same.trans (seed_locate alt use)
  have closed : RepeatedSource.source.Closed :=
    (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
  have src : r.source? = some RepeatedSource.source := by
    unfold RefState.source?
    rw [RefState.initialNet_steps path.steps]
    exact RefState.source_of_steps closed (A := RepeatedTrace.placement) pre
  have table := source_cells use
  refine ⟨located,?_,?_⟩
  · simp only [FrozenFanContact.query,located,src,FiniteSourceHistory.run]
    exact FrozenFanContact.choice (fun i j => by simp [table i j])
  · intro i j
    rw [table]
    cases use <;> cases i <;> rfl

/-- Starting at either first COMM, the direct source query certifies either
    waiting newborn for the public reference, including all reads along every
    quiet continuation after it fires. The reference may fill all other gaps
    arbitrarily. -/
theorem public_grid (alt use : Bool) (v : PublicPrefixReplay.Observers) (rem : Paired)
    (path : Schedule.Trace (RefFire FrontCopyFanHistory.compareRequests) fs (FirstCommSeed.state alt) r)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ ((Site.grid use).pos alt,(Site.grid use).neg alt)) :
    NestedSpreadReplay.Crosses r ((Site.grid use).pos alt) ((Site.grid use).neg alt) true
      (fun _ => PublicPrefixReplay.reference v rem) := by
  have closed : RepeatedSource.source.Closed :=
    (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
  obtain ⟨_,verified,_⟩ := (HistoryOracle.RepeatedBinderRuns.ninth_comm alt).2.2.labels
  have pre := (PublicPrefixReplay.native_of_verified v closed
    (.nil : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) 0
      (refInit RepeatedTrace.placement RepeatedSource.source) _) verified).1
  exact PublicPrefixReplay.cross_frozen v rem closed (pre.append path).steps (delayed_grid alt use path skip).2.1

/-- The next physically scheduled contact determines the site before the
    source history or the continuation is chosen. For every exposing history,
    preserving its four bindings is equivalent to taking the actual charge.
    All public source references replay the same frames to the read endpoint. -/
theorem public_interval (alt : Bool)
    (delay : Schedule.Trace (Fire FrontCopyMachine.machine) cs (graphOf (FirstCommSeed.raw alt)) q)
    (before : FirstCommPhysicalPrefixes.NoMeeting cs) (event : Fire FrontCopyMachine.machine q c u)
    (fan : (c.commit.bind Action.pairing).isSome = true) :
    ∃ g fs f, ∃ s : Site, graphOf g = q ∧ cs = fs.map GroupedReferenceProjection.charge ∧
      c = GroupedReferenceProjection.charge f ∧
      s.Origin (afterDelay alt g fs).past f.positiveId f.negativeId ∧
      c.commit.bind Action.pairing = some true ∧
      (∀ moves, s.Seen moves → ∀ i j,
        s.probe moves (afterDelay alt g fs) f.positiveId f.negativeId i j =
          some (if i == j then [s.expected i] else [])) ∧
      (∀ moves, s.Seen moves → ∀ d, PreservesBinding (BindingChoice.binding
        (s.probe moves (afterDelay alt g fs) f.positiveId f.negativeId)) d ↔
          c.commit.bind Action.pairing = some d) ∧
      ∀ {ds v}, Schedule.Trace (Fire FrontCopyMachine.machine) ds u v →
        FirstCommPhysicalPrefixes.NoMeeting ds → ∃ hs r, ds = hs.map GroupedReferenceProjection.charge ∧
          (∀ observers rem, Schedule.Trace (RefFire (PublicPrefixReplay.reference observers rem))
            ((FirstCommSeed.state alt).past.reverse ++ (fs ++ f :: hs)) RepeatedTrace.initial r) ∧
          (∀ fuel, FirstCommReadback.atFuel r fuel = GroupedKeyedObservation.atFuel v fuel) ∧
          ∀ t, RetainedRoot.physical v t ↔ (IntervalRoot.reference FirstCommReadback.keyAt).denotes r t := by
  obtain ⟨ann,g,fs,f,s,here,paid,cost,_,origin,cells,_,tail⟩ :=
    RepeatedPostCommSource.all_continuations alt delay before event fan
  refine ⟨g,fs,f,s,here,paid,cost,origin,ann,fun moves seen => (cells moves seen).1,?_,?_⟩
  · intro moves seen d
    rw [(cells moves seen).2.2 d,ann]
    simp [eq_comm]
  · intro ds v path off
    obtain ⟨h,hs,_,charges,_,verified,reads,roots⟩ := tail path off
    have closed : RepeatedSource.source.Closed :=
      (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
    exact ⟨hs,_,charges,fun observers rem =>
      (PublicPrefixReplay.of_verified observers closed
        (.nil : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) 0
          (refInit RepeatedTrace.placement RepeatedSource.source) _) verified).2 observers rem,reads,roots⟩

end S8S10.PortOrigin.RepeatedNewbornObservation
