import S8S10.HistoryOracleDomain
import S8S10.BindingChoice
import S8S10.MeetingSourceWitness
import S8S10.OpenHistoryMeeting
import S8S10.RepeatedBinderMeeting
import S8S10.RepeatedEarlyMeetings
import S8S10.Problem

namespace S8S10.PortOrigin.HistoryOracle
open Source (Addr)

/-- Different finite developments may provide different source records for
    the same site. A record carries evidence of real source exposure. -/
inductive Observation : Site → Type
  | repeated (moves : List Addr) (part : Development.Marked)
      (seen : RepeatedHistoryMeeting.Seen moves i part) : Observation (.repeated i)
  | openCut (moves : List Addr) (seen : OpenLocalHistory.Exposes moves) : Observation .openCut
  | binderCross (moves : List Addr) (seen : RepeatedBinderHistory.Exposes moves) : Observation .binderCross
  | outerIdentity (moves : List Addr) (seen : RepeatedIdentityHistory.Exposes moves) : Observation .outerIdentity
  | useGrid (moves : List Addr) (seen : RepeatedBinderHistory.Exposes moves) : Observation (.useGrid j)

def Site.Wire : Site → Type
  | .repeated _ => Addr × Addr
  | .openCut => OpenLocalHistory.Wire
  | .binderCross => RepeatedBinderHistory.Wire
  | .outerIdentity => RepeatedIdentityHistory.Wire
  | .useGrid _ => RepeatedBinderHistory.Wire

def Observation.probe : {s : Site} → Observation s → RefState → Nat → Nat →
    Bool → Bool → Option (List s.Wire)
  | _, .repeated _ part _, r, p, n => RepeatedHistoryMeeting.probe part r p n
  | _, .openCut moves _, r, p, n => OpenHistoryMeeting.probe moves r p n
  | _, .binderCross moves _, r, p, n => RepeatedBinderMeeting.probe moves r p n
  | _, .outerIdentity moves _, r, p, n => RepeatedEarlyMeetings.identityProbe moves r p n
  | .useGrid j, .useGrid moves _, r, p, n => RepeatedEarlyMeetings.gridProbe moves j r p n

def witness : (s : Site) → Observation s
  | .repeated i => .repeated MeetingSourceWitness.repeatedMoves
      (MeetingSourceWitness.repeatedPart i) (MeetingSourceWitness.repeatedSeen i)
  | .openCut => .openCut MeetingSourceWitness.openMoves MeetingSourceWitness.openSeen
  | .binderCross => .binderCross RepeatedBinderHistory.defaultMoves RepeatedBinderHistory.defaultSeen
  | .outerIdentity => .outerIdentity RepeatedIdentityHistory.defaultMoves RepeatedIdentityHistory.defaultSeen
  | .useGrid _ => .useGrid RepeatedBinderHistory.defaultMoves RepeatedBinderHistory.defaultSeen

private theorem agree (known : Located s r p n) (a b : Observation s) (i j : Bool) :
    a.probe r p n i j = b.probe r p n i j := by
  obtain ⟨⟨_,_,pre⟩, exposed⟩ := known
  cases a with
  | repeated _ _ seen =>
    cases b with
    | repeated _ _ seen' =>
      exact RepeatedHistoryMeeting.same_wires pre pre exposed exposed seen seen' i j
  | openCut _ seen =>
    cases b with
    | openCut _ seen' =>
      exact OpenHistoryMeeting.same_wires pre exposed.2 exposed.1 pre exposed.2 exposed.1 seen seen' i j
  | binderCross _ seen =>
    cases b with
    | binderCross _ seen' =>
      exact (RepeatedBinderMeeting.physical_wires exposed.2 seen i j).trans
        (RepeatedBinderMeeting.physical_wires exposed.2 seen' i j).symm
  | outerIdentity _ seen =>
    cases b with
    | outerIdentity _ seen' =>
      exact (RepeatedEarlyMeetings.identity_wires pre exposed.2 seen i j).trans
        (RepeatedEarlyMeetings.identity_wires pre exposed.2 seen' i j).symm
  | useGrid _ seen =>
    cases b with
    | useGrid _ seen' =>
      exact (RepeatedEarlyMeetings.grid_wires exposed.2 seen i j).trans
        (RepeatedEarlyMeetings.grid_wires exposed.2 seen' i j).symm

/-- At these sites classification has already been derived from lexical
    binding. This function is used only to state that theorem, never to
    implement the query. -/
private def provedChoice : Site → Bool
  | .repeated _ | .outerIdentity | .useGrid _ => true
  | .openCut | .binderCross => false

private theorem evidence (known : Located s r p n) (obs : Observation s) :
    (∀ i j, (obs.probe r p n i j).isSome = true) ∧
    (∀ c, PreservesBinding (BindingChoice.binding (obs.probe r p n)) c ↔ c = provedChoice s) := by
  obtain ⟨⟨_,_,pre⟩, exposed⟩ := known
  cases obs with
  | repeated moves part seen =>
    constructor
    · intro i j
      rw [Observation.probe, RepeatedHistoryMeeting.physical_wires pre exposed seen]
      rfl
    · exact RepeatedHistoryMeeting.requires_ann pre exposed seen
  | openCut moves seen =>
    constructor
    · intro i j
      rw [Observation.probe, OpenHistoryMeeting.physical_wires pre exposed.2 exposed.1 seen]
      rfl
    · exact OpenHistoryMeeting.requires_comm pre exposed.2 exposed.1 seen
  | binderCross moves seen =>
    constructor
    · intro i j
      rw [Observation.probe, RepeatedBinderMeeting.physical_wires exposed.2 seen]
      rfl
    · exact RepeatedBinderMeeting.requires_comm exposed.2 seen
  | outerIdentity moves seen =>
    exact RepeatedEarlyMeetings.diagonal (w := fun i _ => RepeatedIdentityHistory.expected i)
      (RepeatedEarlyMeetings.identity_wires pre exposed.2 seen)
  | @useGrid j moves seen =>
    exact RepeatedEarlyMeetings.diagonal (w := fun _ b => RepeatedBinderHistory.expected b j)
      (RepeatedEarlyMeetings.grid_wires exposed.2 seen)

/-- A reference answer is supported by a finite source observation whose
    lexical wires are preserved by that native patch. -/
def SupportedChoice (r : RefState) (p n : Nat) (c : Bool) : Prop :=
  ∃ s, Located s r p n ∧ ∃ obs : Observation s,
    PreservesBinding (BindingChoice.binding (obs.probe r p n)) c

def paired : Paired := fun r p n => SupportedChoice r p n true

def queryWith (provide : (s : Site) → Observation s) (r : RefState) (p n : Nat) : Option Bool := do
  let site ← locate r p n
  BindingChoice.select ((provide site).probe r p n)

def query := queryWith witness

/-- A recognized physical meeting always has a usable finite source record,
    and every independently supplied record gives exactly the semantic answer. -/
theorem queryWith_iff (provide : (s : Site) → Observation s)
    (path : Schedule.Steps (RefStep o) k ⟨g, []⟩ r) :
    queryWith provide r p n = some c ↔ SupportedChoice r p n c := by
  constructor
  · intro h
    obtain ⟨s, hs, hit⟩ := Option.bind_eq_some_iff.mp h
    have known := (locate_iff path).mp hs
    exact ⟨s, known, provide s, (((BindingChoice.select_eq_some_iff _ _).mp hit).2 c).mpr rfl⟩
  · rintro ⟨s, known, obs, preserves⟩
    have eq : (provide s).probe r p n = obs.probe r p n :=
      funext fun i => funext fun j => agree known _ _ i j
    have data := evidence known obs
    have choice := (data.2 c).mp preserves
    rw [queryWith, known.recognized]
    change BindingChoice.select ((provide s).probe r p n) = some c
    rw [eq]
    apply (BindingChoice.select_eq_some_iff _ _).mpr
    exact ⟨data.1, choice ▸ data.2⟩

theorem domain_iff (path : Schedule.Steps (RefStep o) k ⟨g, []⟩ r) :
    (query r p n).isSome = true ↔ ∃ s, Located s r p n := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨s,known,_⟩ := (queryWith_iff witness path).mp h
    exact ⟨s,known⟩
  · rintro ⟨s,known⟩
    exact ⟨provedChoice s, (queryWith_iff witness path).mpr
      ⟨s, known, witness s, ((evidence known (witness s)).2 _).mpr rfl⟩⟩

theorem query_iff (path : Schedule.Steps (RefStep o) k ⟨g, []⟩ r) :
    query r p n = some c ↔ SupportedChoice r p n c :=
  queryWith_iff witness path

theorem query_at_repeated (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (pair : RepeatedRecognition.Exposes r p n i) : query r p n = some true := by
  have known : Located (.repeated i) r p n := ⟨⟨o,k,pre⟩,pair⟩
  exact (query_iff pre).mpr ⟨_,known,witness _, ((evidence known _).2 _).mpr rfl⟩

theorem query_at_open (pre : Schedule.Steps (RefStep o) k Trace.openStart r)
    (first : Trace.NoEarlierFan r) (pair : LiveFan r p n) : query r p n = some false := by
  have known : Located .openCut r p n := ⟨⟨o,k,pre⟩,pair,first⟩
  exact (query_iff pre).mpr ⟨_,known,witness _, ((evidence known _).2 _).mpr rfl⟩

theorem query_at_binder (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (pair : LiveFan r p n) (hit : RepeatedBinderPorts.matches r p n = true) :
    query r p n = some false := by
  have known : Located .binderCross r p n := ⟨⟨o,k,pre⟩,pair,hit⟩
  exact (query_iff pre).mpr ⟨_,known,witness _, ((evidence known _).2 _).mpr rfl⟩

theorem query_at_identity (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (pair : LiveFan r p n) (hit : RepeatedRecognition.birthKey r.past p n = some RepeatedIdentityPorts.key) :
    query r p n = some true := by
  have known : Located .outerIdentity r p n := ⟨⟨o,k,pre⟩,pair,hit⟩
  exact (query_iff pre).mpr ⟨_,known,witness _, ((evidence known _).2 _).mpr rfl⟩

theorem query_at_grid (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (pair : LiveFan r p n) (hit : RepeatedGridPorts.matchesAt r p n j = true) :
    query r p n = some true := by
  have known : Located (.useGrid j) r p n := ⟨⟨o,k,pre⟩,pair,hit⟩
  exact (query_iff pre).mpr ⟨_,known,witness _, ((evidence known _).2 _).mpr rfl⟩

/-- A total reference oracle may be extended arbitrarily away from this
    domain. On it, the candidate realizer only supplies a fallback function. -/
def extend (fallback : Oracle) : Oracle := fun r p n => (query r p n).getD (fallback r p n)

theorem answers_on (known : Located s r p n) (fallback : Oracle) :
    extend fallback r p n = true ↔ paired r p n := by
  obtain ⟨o,k,pre⟩ := known.1
  have path : Schedule.Steps (RefStep o) k ⟨s.start.net,[]⟩ r := by cases s <;> exact pre
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp ((domain_iff path).mpr ⟨s, known⟩)
  change _ ↔ SupportedChoice r p n true
  rw [← query_iff path, extend, h]
  simp

/-- Fire the physical pair named in the query. The prefix uses the same
    extended oracle, and the new frame records the source-justified bit. -/
theorem fire_of_query (path : Schedule.Steps (RefStep (extend fallback)) k ⟨g, []⟩ r)
    (active : LiveFan r p n) (h : query r p n = some c) :
    ∃ f u, RefFire (extend fallback) r f u ∧ f.action.pairing = some c ∧
      SupportedChoice r p n c ∧
      Schedule.Steps (RefStep (extend fallback)) (k+1) ⟨g, []⟩ u ∧
      f.positiveId = p ∧ f.negativeId = n := by
  have selected : extend fallback r p n = c := by simp [extend,h]
  obtain ⟨rhs, patch⟩ := Option.isSome_iff_exists.mp
    (nativeRhs_total .dupPos .dupNeg rfl rfl (extend fallback r p n))
  have step := RefFire.fire active patch
  exact ⟨_,_,step,by simp [frameOf,actionOf,selected],(query_iff path).mp h,
    path.snoc ⟨_,step⟩,rfl,rfl⟩

end S8S10.PortOrigin.HistoryOracle
