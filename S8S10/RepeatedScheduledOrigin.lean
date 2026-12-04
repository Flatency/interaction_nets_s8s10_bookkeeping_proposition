import S8S10.RepeatedNewbornObservation

namespace S8S10.PortOrigin.RepeatedScheduledOrigin

open SecondMeetingBinding (Site)
open RepeatedGridPorts (birthUse traceUse)
open RepeatedRecognition (atBirth survived birthKey)

/-- A positive principal born at the binder pin of a LAM copy cannot also
    have been born at a COMM output, even if its allocator handle is reused. -/
theorem lam_excludes_comm (h : birthKey past p n = some key) :
    traceUse .fork p past = none := by
  induction past with
  | nil => rfl
  | cons f fs ih =>
    by_cases born : atBirth f p n
    · obtain ⟨tag,_,pos,_⟩ := RepeatedRecognition.atBirth_layout.mp born
      have absent : (p,Tag.dupPos) ∉ f.before.nodes := fun mem => f.before.fresh_disjoint mem 2 pos
      have kept : RepeatedGridPorts.End.kept .fork f p = false := by
        simp [RepeatedGridPorts.End.kept,RepeatedGridPorts.End.tag,absent]
      rw [traceUse,kept,if_neg (by decide)]
      unfold birthUse
      split <;> simp_all [guard,failure]
      intro _ _ _ endpoint _
      cases endpoint <;> rfl
    · by_cases keep : survived f p n
      · have kept : RepeatedGridPorts.End.kept .fork f p = true := by
          simp [RepeatedGridPorts.End.kept,RepeatedGridPorts.End.tag,keep.1,keep.2.2.1,keep.2.2.2.1]
        rw [traceUse,kept,if_pos rfl]
        exact ih (by simpa [birthKey,born,keep] using h)
      · simp [birthKey,born,keep] at h

/-- Decode the two producers in the actual history. The caller provides
    only the principals of the scheduled event. -/
def locate (r : RefState) (p n : Nat) : Option Site :=
  match traceUse .fork p r.past with
  | some use => if traceUse .application n r.past = some use then some (.grid use) else none
  | none => if birthKey r.past p n = some RepeatedIdentityPorts.key then some .outerIdentity else none

theorem locate_iff (s : Site) : locate r p n = some s ↔ s.Origin r.past p n := by
  cases s with
  | grid use =>
    unfold locate Site.Origin
    cases pos : traceUse .fork p r.past <;> split <;> simp_all
    constructor <;> rintro ⟨a,b⟩ <;> subst_vars <;> simp_all
  | outerIdentity =>
    change _ ↔ birthKey r.past p n = some RepeatedIdentityPorts.key
    constructor
    · unfold locate
      cases pos : traceUse .fork p r.past <;> split <;> simp_all
    · intro h
      simp [locate,lam_excludes_comm h,h]

open RepeatedBinderHistory (Exposes window expected positive xBinder)
open RepeatedSource (siteF siteX)
open RepeatedNextMeeting (afterDelay)
open FirstCommPhysicalPrefixes (NoMeeting)
open GroupedReferenceProjection (charge)
open Schedule (Trace)

/-- Resolve a wire's variable and lexical owner in the recorded substitution
    result. The two lists are paths through the source copying history. -/
def origins (moves : List Source.Addr) (w : RepeatedBinderHistory.Wire) : Option (List Source.Addr × List Source.Addr) := do
  let saved ← window moves w.outerUse
  let binder ← Source.binderAt saved.term.erase w.occurrence
  return (← SourceEventOrigins.read RepeatedSource.initial saved.term w.occurrence,
          ← SourceEventOrigins.read RepeatedSource.initial saved.term binder)

def wiresAt (moves : List Source.Addr) (r : RefState) (p n : Nat) (i j : Bool) :
    Option (List (List Source.Addr × List Source.Addr)) := do
  let .grid use ← locate r p n | none
  let ws ← (Site.grid use).probe moves r p n i j
  ws.mapM (origins moves)

private theorem origins_expected (seen : Exposes moves) (i use : Bool) :
    origins moves (expected i use) =
      some ([siteF i,siteX use],[siteF i,xBinder.origin]) := by
  obtain ⟨_,w,_,hit,_,bound,_⟩ := RepeatedNewbornCrossing.owner_iff seen seen use i i
  obtain ⟨occ,lam⟩ := RepeatedNewbornCrossing.source_parents hit use
  simp [origins,show (expected i use).outerUse = positive i from rfl,hit,bound,occ,lam]

/-- At a newborn, independently vary the purported binder's call k.
    The physical pair, the source variable and the owner are read before
    comparing their origins. -/
theorem wires_iff (loc : locate r p n = some (.grid use)) (seen : Exposes moves)
    (cells : ∀ i j, (Site.grid use).probe moves r p n i j =
      some (if i == j then [expected i use] else [])) (i j k : Bool) :
    wiresAt moves r p n i j = some [([siteF i,siteX use],[siteF k,xBinder.origin])] ↔ i = j ∧ k = i := by
  have distinct (x y : Bool) : siteF x = siteF y ↔ x = y := by cases x <;> cases y <;> decide
  by_cases same : i = j
  · subst j
    simp [wiresAt,loc,cells,List.mapM,List.mapM.loop,origins_expected seen,distinct,eq_comm]
  · simp [wiresAt,loc,cells,same,List.mapM,List.mapM.loop]

/-- One physical event selects one source site before any observer,
    source development or finite continuation is supplied. -/
theorem next (alt : Bool)
    (delay : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FirstCommSeed.raw alt)) q)
    (before : NoMeeting cs) (event : Fire FrontCopyMachine.machine q c u)
    (fan : (c.commit.bind Action.pairing).isSome = true) :
    ∃ g fs f, ∃ s : Site, let r := afterDelay alt g fs
      graphOf g = q ∧ cs = fs.map charge ∧ c = charge f ∧
      locate r f.positiveId f.negativeId = some s ∧ c.commit.bind Action.pairing = some true ∧
      (∃ moves, s.Seen moves ∧ BindingChoice.select (s.probe moves r f.positiveId f.negativeId) = some true) ∧
      (∀ moves, s.Seen moves → ∀ d, PreservesBinding
        (BindingChoice.binding (s.probe moves r f.positiveId f.negativeId)) d ↔ d = true) ∧
      (∀ use, s = .grid use → ∀ moves, Exposes moves → ∀ i j k,
        wiresAt moves r f.positiveId f.negativeId i j =
          some [([siteF i,siteX use],[siteF k,xBinder.origin])] ↔ i = j ∧ k = i) ∧
      ∀ {ds v}, Trace (Fire FrontCopyMachine.machine) ds u v → NoMeeting ds →
        ∃ hs endpoint, ds = hs.map charge ∧
          (∀ observers rem, Trace (RefFire (PublicPrefixReplay.reference observers rem))
            ((FirstCommSeed.state alt).past.reverse ++ (fs ++ f :: hs)) RepeatedTrace.initial endpoint) ∧
          (∀ fuel, FirstCommReadback.atFuel endpoint fuel = GroupedKeyedObservation.atFuel v fuel) ∧
          ∀ t, RetainedRoot.physical v t ↔ (IntervalRoot.reference FirstCommReadback.keyAt).denotes endpoint t := by
  obtain ⟨g,fs,f,s,here,paid,cost,origin,ann,table,choice,tail⟩ :=
    RepeatedNewbornObservation.public_interval alt delay before event fan
  have loc := (locate_iff s).mpr origin
  refine ⟨g,fs,f,s,here,paid,cost,loc,ann,?_,?_,?_,tail⟩
  · have seen := s.defaultSeen
    exact ⟨_,seen,(BindingChoice.select_eq_some_iff ..).mpr
      (RepeatedEarlyMeetings.diagonal (w := fun i _ => s.expected i) (table _ seen))⟩
  · intro moves seen d
    rw [choice moves seen d,ann]
    simp [eq_comm]
  · rintro use rfl moves seen i j k
    exact wires_iff loc seen (table moves seen) i j k

end S8S10.PortOrigin.RepeatedScheduledOrigin
