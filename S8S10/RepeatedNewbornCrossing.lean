import S8S10.RepeatedSecondSourceReplay
import S8S10.SourceEventOrigins
import S8S10.CompiledForkCells

namespace S8S10.PortOrigin.RepeatedNewbornCrossing

open Schedule (Trace)
open SecondMeetingBinding (Site)
open FirstCommSeed (raw state)
open GroupedReferenceProjection (Framed charge)
open FirstCommPhysicalPrefixes (NoMeeting)
open RepeatedNextMeeting (afterDelay endpoint)
open HistoryOracle.RepeatedBinderRuns (commFrame meeting)
open RepeatedBinderHistory (window positive expected Exposes)
open RepeatedGridPorts (birthUse traceUse)
open RepeatedSource (markAt siteX siteF)

/-- Read the positive principal's producing pin in the actual first COMM patch. -/
def outputUse (alt : Bool) (p : Nat) :=
  birthUse .fork (commFrame alt) (meeting alt).past p

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem output_at (alt : Bool) (s : Site) :
    outputUse alt (s.pos alt) = (match s with | .grid use => some use | .outerIdentity => none) := by
  cases alt <;> cases s with
  | outerIdentity => decide +kernel
  | grid j => cases j <;> decide +kernel

private def forkAt (n : Nat) := Compiler.CompiledForks.rootLookup RepeatedTrace.placement RepeatedSource.source n
def outerFork := (forkAt 10).get (by decide)
def innerFork := (forkAt 15).get (by decide)
def innerOwner : Source.Addr := [.body,.fn]
def occurrence (use : Bool) : Source.Addr := [if use then .arg else .fn]

/-- Read the ninth interaction and either newborn grid in one real source
    successor. Both four-cell probes start from the compiler's fork lookup. -/
theorem fork_tables :
    ∃ u, FiniteSourceHistory.step RepeatedSource.initial [] = some u ∧
      BindingChoice.select (SourceEventCells.nestedProbe u [] innerOwner
        (CompilerForkPath.arm outerFork) (CompilerForkPath.arm innerFork)) = some false ∧
      ∀ use, BindingChoice.select (SourceEventCells.probe u [] innerOwner (occurrence use)
        (CompilerForkPath.arm outerFork) (CompilerForkPath.arm outerFork)) = some true := by
  have a : forkAt 10 = some outerFork := (Option.some_get _).symm
  have b : forkAt 15 = some innerFork := (Option.some_get _).symm
  obtain ⟨u,fire,comm,outputs⟩ := CompiledForkCells.crossing_and_outputs (cut := []) (owner := innerOwner)
    (actual := RepeatedSource.callee) a b (by decide) (by decide) (by decide)
  exact ⟨u,fire,comm,fun use => (outputs use).2 (occurrence use) (by cases use <;> decide)⟩

/-- In either source development, the same static occurrence resolves to
    the binder of precisely its own dynamic call. Both owners are read. -/
theorem owner_iff (left : Exposes leftMoves) (right : Exposes rightMoves) (use i j : Bool) :
    ∃ a b, window leftMoves (positive i) = some a ∧ window rightMoves (positive j) = some b ∧
      markAt b.term (expected j use).occurrence = some ⟨siteX use,[siteF j]⟩ ∧
      Source.binderAt b.term.erase (expected j use).occurrence = some (expected j use).binder ∧
      (markAt a.term [] = markAt b.term (expected j use).binder ↔ i = j) := by
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (left i)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (right j)
  have ma := RepeatedBinderHistory.window_marks ha use
  have mb := RepeatedBinderHistory.window_marks hb use
  have wires := RepeatedBinderHistory.source_wires right j use
  simp only [RepeatedBinderHistory.wires,hb,Option.map_some,Option.some.injEq] at wires
  have mem : expected j use ∈ RepeatedBinderHistory.localWires b (positive j) (RepeatedBinderHistory.negative use) := by
    simp [wires]
  obtain ⟨v,_,found⟩ := List.mem_filterMap.mp mem
  simp only [RepeatedBinderHistory.localWires] at *
  split at found <;> try contradiction
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨owner,lex,found⟩ := Option.bind_eq_some_iff.mp found
  split at found <;> try contradiction
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp found
  have fields := Option.some.inj eq
  have hv := congrArg RepeatedBinderHistory.Wire.occurrence fields
  have ho := congrArg RepeatedBinderHistory.Wire.binder fields
  refine ⟨a,b,ha,hb,mb.2,?_,?_⟩
  · exact hv ▸ ho ▸ lex
  · change (markAt a.term [] = markAt b.term [] ↔ i = j)
    rw [ma.1,mb.1]
    cases i <;> cases j <;> decide

/-- Decode a saved variable and its lexical owner against the original
    syntax. Their second addresses name different nodes. The first address
    recovers the outer call even if its copied shell has since disappeared. -/
theorem source_parents (hw : window moves (positive i) = some w) (use : Bool) :
    SourceEventOrigins.read RepeatedSource.initial w.term (expected i use).occurrence =
      some [siteF i,siteX use] ∧
    SourceEventOrigins.read RepeatedSource.initial w.term (expected i use).binder =
      some [siteF i,RepeatedBinderHistory.xBinder.origin] := by
  have marks := RepeatedBinderHistory.window_marks hw use
  have start : FiniteSourceHistory.Reach (FiniteSourceHistory.initial RepeatedSource.source) RepeatedSource.initial := .refl _
  have atUse : markAt RepeatedSource.initial (siteF i) = some (positive i) := by cases i <;> decide
  have atX : markAt RepeatedSource.initial (siteX use) = some (RepeatedBinderHistory.negative use) := by
    cases use <;> decide
  have atLam : markAt RepeatedSource.initial RepeatedBinderHistory.xBinder.origin =
      some RepeatedBinderHistory.xBinder := by decide
  change ((markAt w.term _).bind _) = _ ∧ ((markAt w.term []).bind _) = _
  rw [marks.2,marks.1]
  exact ⟨SourceMarkWords.inserted_origins start atUse atX,
    SourceMarkWords.inserted_origins start atUse atLam⟩

/-- Select an enabled newborn by its output pin before choosing a suffix.
    The prefix is any fan-free delay from either first COMM. Each later
    quotient prefix is lifted from this particular physical successor. -/
theorem cross_output (alt use : Bool) (delay : Trace Framed fs (raw alt) g)
    (off : SoleFanAncestry.separate fs = true) :
    ∃ f u, Framed g f u ∧ outputUse alt f.positiveId = some use ∧
      traceUse .fork f.positiveId (afterDelay alt g fs).past = some use ∧
      traceUse .application f.negativeId (afterDelay alt g fs).past = some use ∧
      (∀ moves, Exposes moves → ∀ i j,
        (Site.grid use).probe moves (afterDelay alt g fs) f.positiveId f.negativeId i j =
          some (if i == j then [expected i use] else [])) ∧
      (∀ d, PreservesBinding (BindingChoice.binding ((Site.grid use).probe
        RepeatedBinderHistory.defaultMoves (afterDelay alt g fs) f.positiveId f.negativeId)) d ↔ d = true) ∧
      HistoryOracle.query (afterDelay alt g fs) f.positiveId f.negativeId = some true ∧
      (∃ src, FiniteSourceHistory.step RepeatedSource.initial [] = some src ∧
        BindingChoice.select (SourceEventCells.nestedProbe src [] innerOwner
          (CompilerForkPath.arm outerFork) (CompilerForkPath.arm innerFork)) = (commFrame alt).action.pairing ∧
        BindingChoice.select (SourceEventCells.probe src [] innerOwner (occurrence use)
          (CompilerForkPath.arm outerFork) (CompilerForkPath.arm outerFork)) = f.action.pairing) ∧
      f.action = actionOf .dupPos .dupNeg true ∧
      ∀ {ds target}, Trace (Fire GroupedRequestMachine.machine) ds (graphOf u) target → NoMeeting ds →
        ∃ hs r, ds = hs.map charge ∧
          Trace HistoryOracle.VerifiedFire ((state alt).past.reverse ++ (fs ++ f :: hs)) RepeatedTrace.initial r ∧
          (∀ k, FirstCommReadback.atFuel r k = GroupedKeyedObservation.atFuel target k) ∧
          ∀ v, RetainedRoot.physical target v ↔ (IntervalRoot.reference FirstCommReadback.keyAt).denotes r v := by
  let s := Site.grid use
  obtain ⟨u,edge⟩ := NextMeetingDecision.exists_ann alt s delay off
  have path := FirstCommPhysicalPrefixes.native delay off (fun _ _ _ => false) (state alt).past
  rw [FirstCommSeed.erase_raw] at path
  have tr := SecondMeetingBinding.tracked alt s path off
  refine ⟨_,u,edge,output_at alt s,tr.origin.1,tr.origin.2,?_,?_,
    RepeatedSecondSourceReplay.query_next alt delay off edge rfl,?_,rfl,?_⟩
  · exact fun _ seen => SecondMeetingBinding.four_cells tr seen
  · exact NextMeetingDecision.source_iff alt s delay off (Site.defaultSeen s)
  · obtain ⟨src,fire,comm,ann⟩ := fork_tables
    exact ⟨src,fire,comm,ann use⟩
  · intro ds target suffix quiet
    have closed : RepeatedSource.source.Closed :=
      (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
    obtain ⟨h,hs,last,tail,charges⟩ := FirstCommPhysicalPrefixes.lift_frames closed suffix rfl
      (((FirstCommSeed.physical alt).append delay).append (.cons edge .nil))
    have late := FirstCommPhysicalPrefixes.separate_of_charges (charges ▸ quiet)
    have early : SoleFanAncestry.separate fs.reverse = true := by simpa [SoleFanAncestry.separate] using off
    obtain ⟨fuel,root⟩ := RepeatedNextReadback.read_after alt delay early edge rfl tail late
    exact ⟨hs,_,charges,RepeatedSecondSourceReplay.verified_interval alt delay off edge rfl tail
      (by simpa [SoleFanAncestry.separate] using late),last ▸ fuel,last ▸ root⟩

/-- Conversely, start with the scheduler's actual next event. The first
    COMM output lookup separates the two newborns from the waiting I pair.
    The caller supplies neither the site, the pairing bit nor a later NF. -/
theorem scheduled (alt : Bool) (delay : Trace Framed fs (raw alt) g)
    (before : SoleFanAncestry.separate fs = true) (event : Framed g f u)
    (isFan : f.action.pairing.isSome = true) (tail : Trace Framed hs u h)
    (later : SoleFanAncestry.separate hs = true) :
    (match outputUse alt f.positiveId with
     | none => Site.outerIdentity.Origin (afterDelay alt g fs).past f.positiveId f.negativeId
     | some use => (Site.grid use).Origin (afterDelay alt g fs).past f.positiveId f.negativeId ∧
       ∀ moves, Exposes moves → ∀ i j, (Site.grid use).probe moves (afterDelay alt g fs)
         f.positiveId f.negativeId i j = some (if i == j then [expected i use] else [])) ∧
    f.action.pairing = some true ∧
    Trace HistoryOracle.VerifiedFire ((state alt).past.reverse ++ (fs ++ f :: hs))
      RepeatedTrace.initial (endpoint alt h fs f hs) ∧
    (∀ k, FirstCommReadback.atFuel (endpoint alt h fs f hs) k = GroupedKeyedObservation.atFuel (graphOf h) k) ∧
    ∀ v, RetainedRoot.physical (graphOf h) v ↔
      (IntervalRoot.reference FirstCommReadback.keyAt).denotes (endpoint alt h fs f hs) v := by
  obtain ⟨s,cert⟩ := RepeatedNextMeeting.next_meeting alt delay before event isFan tail later
  refine ⟨?_,by rw [cert.patch]; rfl,
    RepeatedSecondSourceReplay.verified_interval alt delay before event isFan tail later,cert.fuel,cert.root⟩
  have hit := (congrArg (outputUse alt) (Prod.mk.inj cert.position).1).trans (output_at alt s)
  cases s with
  | outerIdentity => simpa only [hit] using cert.origin
  | grid use =>
    rw [hit]
    exact ⟨cert.origin,cert.cells⟩

end S8S10.PortOrigin.RepeatedNewbornCrossing
