import S8S10.SourceHistoryObservations
import S8S10.SourceHistoryCompatibility
import S8S10.RepeatedJointHistory

namespace S8S10.PortOrigin.JointSourceObservations

open Source (Addr)
open HistoryOracle (Site)
open SourceHistoryObservations (Record emit initial saved minimum)
open SourceHistoryCompatibility (report Joint)
open FiniteSourceHistory (log)

/-- The open site retains both ordered lists of complete lexical wires in
    each row. At the six repeated-call sites the full saved object is kept. -/
def Row : Site → Type
  | .openCut => List OpenLocalHistory.Wire × List OpenLocalHistory.Wire
  | .repeated _ => Development.Marked
  | .binderCross | .useGrid _ | .outerIdentity => RepeatedBinderHistory.Window

instance (s : Site) : DecidableEq (Row s) := by cases s <;> unfold Row <;> infer_instance

def view : (s : Site) → Bool → Record s → Row s
  | .openCut, i, w =>
    let cell := fun j => OpenLocalHistory.localWires w (OpenLocalHistory.positive i) (OpenLocalHistory.negative j)
    (cell false,cell true)
  | .repeated _, _, w | .binderCross, _, w | .useGrid _, _, w | .outerIdentity, _, w => w

theorem report_saved (s : Site) (xs : List Addr) (i : Bool) :
    report (emit s) (view s) (initial s) xs i = (saved s xs i).map (view s i) := by
  simp only [report,SourceHistoryObservations.saved_eq]

private theorem open_cells (h : OpenLocalHistory.window xs i = some w) (j : Bool) :
    OpenLocalHistory.localWires w (OpenLocalHistory.positive i) (OpenLocalHistory.negative j) =
      [OpenLocalHistory.expected i j] := by
  have cells := OpenHistoryExtension.row_wires h j
  cases i <;>
    change (OpenLocalHistory.window xs _).bind _ = some _ at cells <;>
    simpa [h] using cells

private theorem call_result (hit : MeetingSourceWitness.readRepeated xs call = some part) :
    RepeatedLocalHistory.contractumAt (RepeatedLocalHistory.shape call) [] = some part := by
  obtain ⟨entries,logged,mem⟩ := MeetingSourceWitness.readRepeated_seen hit
  obtain ⟨_,cut,_,before,after,_,prefixRun,fire,emitted⟩ := (FiniteSourceHistory.mem_log_iff logged).mp mem
  unfold RepeatedHistoryMeeting.emit at emitted
  split at emitted <;> try contradiction
  rename_i key
  have eq := RepeatedLocalHistory.event_shape (FiniteSourceHistory.reach_of_run prefixRun) key
  rw [RepeatedLocalHistory.subtree_after_step fire,RepeatedLocalHistory.contractumAt,eq] at emitted
  simpa only [RepeatedLocalHistory.contractumAt,RepeatedLocalHistory.subtree] using emitted

private theorem shell_unique {site : SecondMeetingBinding.Site}
    (a : RepeatedHistoryExtension.savedWindow site xs i = some w)
    (b : RepeatedHistoryExtension.savedWindow site ys i = some v) : w = v :=
  Option.some.inj ((RepeatedJointHistory.saved_iff.mp a).1.symm.trans (RepeatedJointHistory.saved_iff.mp b).1)

/-- The source script producing either successful report can be replaced
    independently. This compares the values and not just the pairing bits. -/
theorem row_unique {s : Site} {v w : Record s} (a : saved s xs i = some w) (b : saved s ys i = some v) :
    view s i w = view s i v := by
  cases s with
  | openCut =>
    exact Prod.ext ((open_cells a false).trans (open_cells b false).symm)
      ((open_cells a true).trans (open_cells b true).symm)
  | repeated call => exact Option.some.inj ((call_result a).symm.trans (call_result b))
  | useGrid j => exact shell_unique (site := .grid j) a b
  | binderCross => exact shell_unique (site := .grid false) a b
  | outerIdentity => exact shell_unique (site := .outerIdentity) a b

def combine (s : Site) (parts : Bool → List Addr) (fuel : Nat) :=
  SourceHistoryCompatibility.merge (emit s) (view s) (initial s) parts fuel

def Provided (s : Site) (parts : Bool → List Addr) := ∀ i, (saved s (parts i) i).isSome = true

theorem combine_sound (hit : combine s parts fuel = some xs) :
    xs.length ≤ fuel ∧ ∀ i, ∃ w v, saved s (parts i) i = some w ∧ saved s xs i = some v ∧
      view s i w = view s i v := by
  obtain ⟨le,rows⟩ := SourceHistoryCompatibility.merge_sound hit
  refine ⟨le,fun i => ?_⟩
  obtain ⟨_,a,b⟩ := rows i
  rw [report_saved] at a b
  obtain ⟨w,hw,e⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨v,hv,e'⟩ := Option.map_eq_some_iff.mp b
  exact ⟨w,v,hw,hv,e.trans e'.symm⟩

/-- The least source budget is unchanged even though the prescribed rows
    may come from completely different legal scripts. The lower bound is
    for one script actually exhibiting both rows. -/
theorem combine_iff (s : Site) (parts : Bool → List Addr) (fuel : Nat) :
    (combine s parts fuel).isSome = true ↔ Provided s parts ∧ minimum s ≤ fuel := by
  constructor
  · intro yes
    obtain ⟨xs,found⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨len,vals⟩ := combine_sound found
    have prev : Provided s parts := fun i => by obtain ⟨w,_,h,_⟩ := vals i; simp [h]
    have both : ∀ i, (saved s xs i).isSome = true := fun i => by obtain ⟨_,v,_,h,_⟩ := vals i; simp [h]
    refine ⟨prev,(SourceHistoryObservations.available_iff s fuel).mp ?_⟩
    rw [SourceHistoryObservations.observation_isSome]
    exact (SourceHistoryObservations.script_iff ..).mpr ⟨xs,len,both⟩
  · rintro ⟨prev,le⟩
    have yes := (SourceHistoryObservations.available_iff s fuel).mpr le
    rw [SourceHistoryObservations.observation_isSome,SourceHistoryObservations.script_iff] at yes
    obtain ⟨xs,len,both⟩ := yes
    refine SourceHistoryCompatibility.merge_iff.mpr ⟨xs,len,fun i => ?_⟩
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (prev i)
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (both i)
    simp only [report_saved,hw,hv,Option.map_some,row_unique hw hv]
    exact ⟨_,rfl,rfl⟩

/-- Construct a public observation from the one synthesized script. -/
def observation (s : Site) (parts : Bool → List Addr) (fuel : Nat) : Option (HistoryOracle.Observation s) :=
  match h : combine s parts fuel with
  | none => none
  | some xs => some (SourceHistoryObservations.record s xs (fun i => by
      obtain ⟨_,v,_,hv,_⟩ := (combine_sound h).2 i
      exact Option.isSome_iff_exists.mpr ⟨v,hv⟩))

theorem observation_iff :
    (observation s parts fuel).isSome = true ↔ Provided s parts ∧ minimum s ≤ fuel := by
  rw [← combine_iff]
  unfold observation
  split <;> simp_all

abbrev Scripts := Site → Bool → List Addr

/-- A lookup first locates the actual principal pair, then checks that the
    submitted rows have a common source witness before choosing a patch. -/
def query (parts : Scripts) (fuel : Nat) (r : RefState) (p n : Nat) := do
  let s ← HistoryOracle.locate r p n
  let obs ← observation s (parts s) fuel
  BindingChoice.select (obs.probe r p n)

/-- Exactly which submitted rows certify an answer, for any preceding
    oracle. In particular a completed row cannot mask a missing other row. -/
theorem query_iff (pre : Schedule.Steps (RefStep o) k ⟨g,[]⟩ r) :
    query parts fuel r p n = some b ↔ ∃ s, HistoryOracle.Located s r p n ∧
      Provided s (parts s) ∧ minimum s ≤ fuel ∧ HistoryOracle.SupportedChoice r p n b := by
  let provider (s : Site) := (observation s (parts s) fuel).getD (SourceHistoryObservations.provide s)
  constructor
  · intro yes
    obtain ⟨s,loc,rest⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨w,hit,bit⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨both,le⟩ := (observation_iff (s := s) (parts := parts s) (fuel := fuel)).mp (by simp [hit])
    refine ⟨s,(HistoryOracle.locate_iff pre).mp loc,both,le,(HistoryOracle.queryWith_iff provider pre).mp ?_⟩
    simpa [HistoryOracle.queryWith,loc,provider,hit] using bit
  · rintro ⟨s,known,both,le,valid⟩
    obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp (observation_iff.mpr ⟨both,le⟩)
    have ans := (HistoryOracle.queryWith_iff provider pre).mpr valid
    simpa [query,HistoryOracle.queryWith,known.recognized,provider,hit] using ans

def observers (v : PublicPrefixReplay.Observers) (parts : Scripts) (supplied : ∀ s, Provided s (parts s)) :
    PublicPrefixReplay.Observers :=
  { v with history := fun s =>
      (observation s (parts s) (minimum s)).get (observation_iff.mpr ⟨supplied s,Nat.le_refl _⟩) }

/-- Keep the public statement and its candidate, observations, and cost
    bound when its seven registered sites are fed independently obtained rows. -/
theorem meets_iff (q : SourcePrefixReplay.Lookup) (v : PublicPrefixReplay.Observers) (rem : Paired)
    (parts : Scripts) (supplied : ∀ s, Provided s (parts s))
    {B : Implementation R M} {I : Interpretation R M} {read : Observer R M} {F : Cost.Bound} :
    MeetsSpec paired (SourceWindowExtension.reference q (observers v parts supplied) rem) B I read F rootObs ↔
      MeetsSpec paired (SourceWindowExtension.reference q v rem) B I read F rootObs :=
  (SourceHistoryObservations.public_meets_iff q (observers v parts supplied) rem).symm.trans
    (SourceHistoryObservations.public_meets_iff q v rem)

end S8S10.PortOrigin.JointSourceObservations
