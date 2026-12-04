import S8S10.FiniteHistoryOracle
import S8S10.SourceHistorySearch
import S8S10.OpenHistoryExtension
import S8S10.SourceOracleCompletion
import S8S10.SourceWindowExtension

namespace S8S10.PortOrigin.SourceHistoryObservations

open HistoryOracle (Site)
open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (firstEvent)

def Record : Site → Type
  | .openCut => OpenLocalHistory.Window
  | .repeated _ => Marked
  | .binderCross | .useGrid _ | .outerIdentity => RepeatedBinderHistory.Window

def initial : Site → Marked
  | .openCut => OpenLocalHistory.initial
  | _ => RepeatedSource.initial

/-- Only source events and the requested occurrences enter the search.
    A repeated-call site observes one contractum; the other sites need two
    independently saved rows. -/
def emit : (s : Site) → SourceHistorySearch.Emit (Record s)
  | .openCut => OpenHistoryExtension.event
  | .repeated call => fun _ => RepeatedHistoryMeeting.emit call
  | .binderCross | .useGrid _ => fun i => RepeatedBinderHistory.emit (RepeatedBinderHistory.positive i)
  | .outerIdentity => fun i t cut u =>
      (RepeatedIdentityHistory.outerResult t cut u).bind
        (RepeatedIdentityHistory.shellWindow · (RepeatedIdentityHistory.positive i))

def saved : (s : Site) → List Addr → Bool → Option (Record s)
  | .openCut, moves, i => OpenLocalHistory.window moves i
  | .repeated call, moves, _ => MeetingSourceWitness.readRepeated moves call
  | .binderCross, moves, i | .useGrid _, moves, i =>
      RepeatedBinderHistory.window moves (RepeatedBinderHistory.positive i)
  | .outerIdentity, moves, i => RepeatedIdentityHistory.window moves (RepeatedIdentityHistory.positive i)

theorem saved_eq (s : Site) (moves : List Addr) (i : Bool) :
    saved s moves i = (firstEvent (emit s i) (initial s) moves).join := by
  cases s with
  | openCut => exact congrArg Option.join (OpenHistoryExtension.watch_eq_firstEvent ..)
  | repeated call =>
    change (FiniteSourceHistory.log _ _ _).bind List.head? = _
    cases h : FiniteSourceHistory.log (RepeatedHistoryMeeting.emit call) RepeatedSource.initial moves <;>
      simp [firstEvent,emit,initial,h]
  | binderCross | useGrid _ =>
    change (FiniteSourceHistory.log _ _ _).bind List.head? = _
    cases h : FiniteSourceHistory.log (RepeatedBinderHistory.emit (RepeatedBinderHistory.positive i)) RepeatedSource.initial moves <;>
      simp [firstEvent,emit,initial,h]
  | outerIdentity =>
    unfold initial emit
    rw [FiniteSourceHistory.firstEvent_project]
    simp only [saved,RepeatedIdentityHistory.window]
    cases FiniteSourceHistory.log RepeatedIdentityHistory.outerResult RepeatedSource.initial moves <;> rfl

def script (s : Site) (fuel : Nat) := SourceHistorySearch.search (emit s) fuel (initial s)

theorem exposes_iff (s : Site) (moves : List Addr) :
    SourceHistorySearch.Exposes (emit s) (initial s) moves ↔ ∀ i, (saved s moves i).isSome = true := by
  unfold SourceHistorySearch.Exposes
  apply forall_congr'
  intro i
  rw [saved_eq]
  cases firstEvent (emit s i) (initial s) moves with
  | none => simp
  | some obs => cases obs <;> simp

theorem script_iff (s : Site) (fuel : Nat) : (script s fuel).isSome = true ↔
    ∃ moves, moves.length ≤ fuel ∧ ∀ i, (saved s moves i).isSome = true := by
  simp only [script,SourceHistorySearch.search_iff,exposes_iff]

def record (s : Site) (xs : List Addr) (seen : ∀ i, (saved s xs i).isSome = true) : HistoryOracle.Observation s :=
  match s with
  | .openCut => .openCut xs seen
  | .binderCross => .binderCross xs seen
  | .useGrid _ => .useGrid xs seen
  | .outerIdentity => .outerIdentity xs seen
  | .repeated i =>
      .repeated xs ((saved (.repeated i) xs false).get (seen false))
        (MeetingSourceWitness.readRepeated_seen (Option.some_get (seen false)).symm)

def observation (s : Site) (fuel : Nat) : Option (HistoryOracle.Observation s) :=
  match h : script s fuel with
  | none => none
  | some xs => some (record s xs ((exposes_iff s xs).mp (SourceHistorySearch.search_sound h).2))

theorem observation_isSome (s : Site) (fuel : Nat) :
    (observation s fuel).isSome = (script s fuel).isSome := by
  unfold observation
  split <;> simp_all

/-- Least number of legal source beta steps exposing this site's records. -/
def minimum : Site → Nat
  | .repeated _ | .openCut => 2
  | .binderCross | .outerIdentity | .useGrid _ => 1

private theorem least (s : Site) :
    (script s (minimum s)).isSome = true ∧ (script s (minimum s - 1)).isSome = false := by
  cases s with
  | repeated i | useGrid i => cases i <;> decide +kernel
  | _ => decide +kernel

theorem available_iff (s : Site) (fuel : Nat) :
    (observation s fuel).isSome = true ↔ minimum s ≤ fuel := by
  rw [observation_isSome]
  constructor
  · intro yes
    apply Classical.byContradiction
    intro short
    have le : fuel ≤ minimum s - 1 := by omega
    obtain ⟨xs,len,rows⟩ := (script_iff s fuel).mp yes
    have smaller := (script_iff s _).mpr ⟨xs,Nat.le_trans len le,rows⟩
    rw [(least s).2] at smaller
    contradiction
  · intro le
    obtain ⟨xs,len,rows⟩ := (script_iff s _).mp (least s).1
    exact (script_iff s _).mpr ⟨xs,Nat.le_trans len le,rows⟩

/-- This provider computes the actual source witnesses. In particular its
    executable definition contains neither beta scripts nor pairing bits. -/
def provide (s : Site) : HistoryOracle.Observation s :=
  (observation s (minimum s)).get ((available_iff s _).mpr (Nat.le_refl _))

def query (fuel : Nat) (r : RefState) (p n : Nat) : Option Bool := do
  let s ← HistoryOracle.locate r p n
  let obs ← observation s fuel
  BindingChoice.select (obs.probe r p n)

private def completion (fuel : Nat) (s : Site) := (observation s fuel).getD (provide s)

/-- An under-budget search has no answer. A successful one is equivalent
    to the public four-port predicate and the exact source budget of the
    causally located site, even under an arbitrary prior native oracle. -/
theorem query_iff (pre : Schedule.Steps (RefStep o) k ⟨g,[]⟩ r) :
    query fuel r p n = some b ↔ ∃ s, HistoryOracle.Located s r p n ∧ minimum s ≤ fuel ∧
      HistoryOracle.SupportedChoice r p n b := by
  constructor
  · intro h
    obtain ⟨s,loc,obs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hit,bit⟩ := Option.bind_eq_some_iff.mp obs
    refine ⟨s,(HistoryOracle.locate_iff pre).mp loc,(available_iff s _).mp (by simp [hit]),?_⟩
    apply (HistoryOracle.queryWith_iff (completion fuel) pre).mp
    simpa [HistoryOracle.queryWith,loc,completion,hit] using bit
  · rintro ⟨s,known,le,valid⟩
    obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp ((available_iff s _).mpr le)
    have h := (HistoryOracle.queryWith_iff (completion fuel) pre).mpr valid
    simpa [query,HistoryOracle.queryWith,known.recognized,completion,hit] using h

theorem query_eq (pre : Schedule.Steps (RefStep o) k ⟨g,[]⟩ r) (budget : 2 ≤ fuel) :
    query fuel r p n = HistoryOracle.query r p n := by
  have iffBit (b : Bool) : query fuel r p n = some b ↔ HistoryOracle.query r p n = some b := by
    rw [query_iff pre,HistoryOracle.query_iff pre]
    refine ⟨fun ⟨_,_,_,h⟩ => h,fun valid => ?_⟩
    obtain ⟨s,loc,obs⟩ := valid
    have bound : minimum s ≤ 2 := by cases s <;> simp [minimum]
    exact ⟨s,loc,Nat.le_trans bound budget,s,loc,obs⟩
  cases left : query fuel r p n with
  | some b => exact ((iffBit b).mp left).symm
  | none =>
    cases right : HistoryOracle.query r p n with
    | none => rfl
    | some b =>
      have wrong := (iffBit b).mpr right
      simp [left] at wrong

/-- The same unresolved pairing relation fills only the sites outside the
    registered domain once the source search has its certified budget. -/
noncomputable def oracle (fuel : Nat) (remaining : Paired) : Oracle :=
  open Classical in fun r p n => (query fuel r p n).getD (decide (remaining r p n))

private theorem queryWith_eq (v w : (s : Site) → HistoryOracle.Observation s)
    (pre : Schedule.Steps (RefStep o) k ⟨g,[]⟩ r) : HistoryOracle.queryWith v r p n = HistoryOracle.queryWith w r p n := by
  have same (b : Bool) := (HistoryOracle.queryWith_iff (r := r) (p := p) (n := n) (c := b) v pre).trans
    (HistoryOracle.queryWith_iff w pre).symm
  cases h : HistoryOracle.queryWith v r p n with
  | some b => exact ((same b).mp h).symm
  | none =>
    cases hit : HistoryOracle.queryWith w r p n with
    | none => rfl
    | some b => have bad := (same b).mpr hit; simp [h] at bad

theorem agreement (budget : 2 ≤ fuel) (obs : (s : Site) → HistoryOracle.Observation s)
    (remaining : Paired) :
    OracleTransport.AgreeOnRuns (oracle fuel remaining) (SourceOracleCompletion.oracle obs remaining) := by
  intro A t r k _ pre p n _
  classical
  have equal : HistoryOracle.query r p n = HistoryOracle.queryWith obs r p n :=
    queryWith_eq HistoryOracle.witness obs pre
  simp only [oracle,query_eq pre budget,equal,SourceOracleCompletion.oracle,RepeatedGridReplay.withSource]

theorem trace_iff (budget : 2 ≤ fuel) (obs : (s : Site) → HistoryOracle.Observation s)
    (ct : t.Closed) (pre : Schedule.Steps (RefStep (oracle fuel remaining)) k (refInit A t) r) :
    Schedule.Trace (RefFire (oracle fuel remaining)) fs r u ↔
      Schedule.Trace (RefFire (SourceOracleCompletion.oracle obs remaining)) fs r u :=
  OracleTransport.AgreeOnRuns.trace_iff (agreement budget obs remaining) ct pre

theorem meets_iff (budget : 2 ≤ fuel) (obs : (s : Site) → HistoryOracle.Observation s)
    (remaining : Paired) {B : Implementation R M} {I : Interpretation R M} {read : Observer R M}
    {F : Cost.Bound} :
    MeetsSpec (SourceOracleCompletion.meaning remaining) (oracle fuel remaining) B I read F rootObs ↔
    MeetsSpec (SourceOracleCompletion.meaning remaining) (SourceOracleCompletion.oracle obs remaining)
      B I read F rootObs := OracleTransport.AgreeOnRuns.meets_iff (agreement budget obs remaining)

/-- Substitute the search-generated records into the full source reference,
    including any added source lookup and its unresolved pairing relation.
    Agreement holds along the reference's own runs, even for completions
    which disagree with the candidate local machine at an uncovered site. -/
def searched (v : PublicPrefixReplay.Observers) : PublicPrefixReplay.Observers := { v with history := provide }

theorem public_agreement (q : SourcePrefixReplay.Lookup) (v : PublicPrefixReplay.Observers) (rem : Paired) :
    OracleTransport.AgreeOnRuns (SourceWindowExtension.reference q (searched v) rem)
      (SourceWindowExtension.reference q v rem) := by
  intro A t r k _ pre p n _
  classical
  simp only [SourceWindowExtension.reference,ForkOperandReplay.reference,ForkChildReference.reference,
    PublicPrefixReplay.reference,ResidualSourceSpec.reference,ThreeUseSourceCompletion.withResidual,
    IdentityForkReplay.oracle,IdentityForkOracle.combined,searched,queryWith_eq provide v.history pre]

theorem public_meets_iff (q : SourcePrefixReplay.Lookup) (v : PublicPrefixReplay.Observers) (rem : Paired)
    {B : Implementation R M} {I : Interpretation R M} {read : Observer R M} {F : Cost.Bound} :
    MeetsSpec paired (SourceWindowExtension.reference q (searched v) rem) B I read F rootObs ↔
      MeetsSpec paired (SourceWindowExtension.reference q v rem) B I read F rootObs :=
  OracleTransport.AgreeOnRuns.meets_iff (public_agreement q v rem)

end S8S10.PortOrigin.SourceHistoryObservations
