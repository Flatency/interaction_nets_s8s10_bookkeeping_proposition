import S8S10.HistoricalPinWindows
import S8S10.SourceExhaustion
import S8S10.FiniteSourceReportDepth

namespace S8S10.PortOrigin.FinitePortCompletion

open Source (Addr)
open Development (Marked)
open CompletePortLamping (PortMap table ports)
open CompleteMeetingKeys (Key)
open CompleteKeyReference (Reports reader)
open CompleteKeyDecisions (Selects)
open FiniteSourceHistory (run step initial redexAddresses)
open CopyScopeHistory (Pins developed)
open SourceTableSemantics (Fires)

/-- A row can be complete only if both columns and this positive port are
    defined. The test never inspects the occupants or the selected patch. -/
def row (P : PortMap) (t : Term) (g : Net Tag) (k : Key) (ps : List Addr) (s : Marked) (i : Bool) : Bool :=
  (P t g true k.1 ps s i).isSome && (P t g false k.2 ps s false).isSome && (P t g false k.2 ps s true).isSome

private theorem required {P : PortMap} {t : Term} {g : Net Tag} {k : Key} (vec : ∀ j,
    ((table s (CompletePortLamping.lexical s) (ports P t g k ps s)) i j).isSome = true) :
    row P t g k ps s i = true := by
  have l := vec false
  have r := vec true
  unfold row
  cases hp : P t g true k.1 ps s i <;> cases hf : P t g false k.2 ps s false <;>
    cases ht : P t g false k.2 ps s true <;> simp_all [table,ports]

/-- Visit every actual ordinary beta prefix with its own script. At the
    depth boundary success requires the inspected term to have no redex. -/
def check (test : List Addr → Marked → Bool) (ps : List Addr) (s : Marked) : Nat → Bool
  | 0 => test ps s && (redexAddresses s).isEmpty
  | n+1 => test ps s && (redexAddresses s).all fun q =>
      (step s q).all fun u => check test (ps ++ [q]) u n

theorem check_sound (ok : check test ps s n = true) (ran : run s xs = some u) :
    test (ps ++ xs) u = true := by
  induction n generalizing ps s xs with
  | zero =>
    obtain ⟨at_,end_⟩ := Bool.and_eq_true_iff.mp ok
    cases xs with
    | nil => cases ran; simpa using at_
    | cons q qs =>
      obtain ⟨m,go,_⟩ := Option.bind_eq_some_iff.mp ran
      have isRed := FiniteSourceHistory.mem_redexAddresses.mpr ⟨m,go⟩
      simp [List.isEmpty_iff.mp end_] at isRed
  | succ n ih =>
    obtain ⟨at_,children⟩ := Bool.and_eq_true_iff.mp ok
    cases xs with
    | nil => cases ran; simpa using at_
    | cons q qs =>
      obtain ⟨m,go,more⟩ := Option.bind_eq_some_iff.mp ran
      have sub := List.all_eq_true.mp children q (FiniteSourceHistory.mem_redexAddresses.mpr ⟨m,go⟩)
      simp only [go,Option.all_some] at sub
      simpa using ih sub more

def absent (t : Term) (g : Net Tag) (k : Key) (i : Bool) (ps : List Addr) (s : Marked) :=
  !row ProducerPortFamilies.map t g k ps s i &&
    (!ProducerEventFamilies.enabled t g k || !row ProducerCrossingPorts.map t g k ps s i)

private theorem no_event_row (ct : t.Closed) (ok : check (absent t g k i) [] (initial t) n = true)
    (old : ProducerEventFamilies.reports t g k xs w) : ¬ ∀ j, (w i j).isSome = true := by
  intro full
  rcases old with orig | ⟨on,crossing⟩
  · obtain ⟨pre,_,s,_,go,eq⟩ := ProducerPortFamilies.row_origin ct orig i
    have no := (Bool.and_eq_true_iff.mp (check_sound ok go)).1
    have yes := required (P := ProducerPortFamilies.map) (fun j => (eq j) ▸ full j)
    simp [yes] at no
  · obtain ⟨s,go,rfl⟩ := (CompletePortLamping.reports_iff _ ct).mp crossing
    have no := (Bool.and_eq_true_iff.mp (check_sound ok go)).2
    have yes := required full
    simp [on,yes] at no

def grouped (t : Term) (g : Net Tag) (k : Key) : Option Pins := do
  let key ← CompleteMeetingKeys.oldKey (SourcePlacementRecovery.fromGraph g) t g k
  FrozenSocketOrigins.pins t g key

def supplement (t : Term) (g : Net Tag) (k : Key) (n : Nat) (i : Bool) : Option Pins :=
  if (GroupedProducerReports.pins t g k).isNone && check (absent t g k i) [] (initial t) n then grouped t g k else none

theorem excludes (ct : t.Closed) (admitted : supplement t g k n i = some p)
    (old : GroupedProducerReports.reports t g k xs w) : ¬ ∀ j, (w i j).isSome = true := by
  unfold supplement at admitted
  split at admitted
  next h =>
    obtain ⟨noPins,scan⟩ := Bool.and_eq_true_iff.mp h
    rcases old with prev | ⟨z,found,_⟩
    · exact no_event_row ct scan prev
    · simp [found] at noPins
  next => cases admitted

private theorem decoded (admitted : supplement t g k n i = some p) : grouped t g k = some p := by
  unfold supplement at admitted; split at admitted <;> first | exact admitted | contradiction

/-- Both pieces of new evidence are finite. The first certifies a missing
    old row, the second a positively exposed source copy window. -/
def reports : Reports := fun t g k xs w => GroupedProducerReports.reports t g k xs w ∨
  ∃ n i p, supplement t g k n i = some p ∧ developed p t xs w

theorem retained (ct : t.Closed) (complete : GroupedProducerReports.reports t g k ys z)
    (all_ : ∀ i j, (z i j).isSome = true) :
    reports t g k xs w ↔ GroupedProducerReports.reports t g k xs w := by
  refine ⟨?_,Or.inl⟩
  rintro (old | ⟨_,i,_,sup,_⟩)
  · exact old
  · exact (excludes ct sup complete (all_ i)).elim

theorem decision_iff (ct : t.Closed) (sup : supplement t g k n i = some p) :
    Selects reports t g k d ↔ (∃ xs, developed p t xs p.cells) ∧ BindingChoice.select p.cells = some d := by
  constructor
  · rintro ⟨xs,w,(old | ⟨_,_,p',other,seen⟩),pick⟩
    · exact (excludes ct sup old (((BindingChoice.select_eq_some_iff w d).mp pick).1 i)).elim
    · cases Option.some.inj ((decoded other).symm.trans (decoded sup))
      cases CopyScopeHistory.value seen
      exact ⟨⟨xs,seen⟩,pick⟩
  · rintro ⟨⟨xs,seen⟩,pick⟩
    exact ⟨xs,p.cells,.inr ⟨n,i,p,sup,seen⟩,pick⟩

theorem trace (old : Schedule.Trace (Fires (reader GroupedProducerReports.reports) t) fs r z) :
    Schedule.Trace (Fires (reader reports) t) fs r z :=
  SourceTableSemantics.mono_trace (fun ⟨k,name,seen⟩ => ⟨k,name,Or.inl seen⟩) old

theorem event_retained (ct : t.Closed) (old : Selects ProducerEventFamilies.reports t g k d) :
    reports t g k xs w ↔ ProducerEventFamilies.reports t g k xs w := by
  obtain ⟨script,z,rd,pick⟩ := old
  exact (retained ct (Or.inl rd) ((BindingChoice.select_eq_some_iff z d).mp pick).1).trans
    (GroupedProducerReports.retained ct (d := d) ⟨script,z,rd,pick⟩)

theorem at_waiting (ct : t.Closed)
    (old : SourceTableSemantics.Justifies (reader ProducerEventFamilies.reports) t r a b d) :
    SourceTableSemantics.Justifies (reader reports) t r a b e ↔
      SourceTableSemantics.Justifies (reader ProducerEventFamilies.reports) t r a b e := by
  obtain ⟨xs,w,⟨k,name,rd⟩,picked⟩ := old
  rw [CompleteKeyDecisions.at_key name,CompleteKeyDecisions.at_key name]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_left fun _ =>
    event_retained ct (show Selects _ _ _ _ d from ⟨xs,w,rd,picked⟩)

/-- The same grouped reports can be observed on cofinal Lamping graph
    continuations, even when a selected occurrence is erased later. -/
def graphReports : Reports := fun t g k xs w => HistoricalPinWindows.reports t g k xs w ∨
  ∃ n i p, supplement t g k n i = some p ∧ HistoricalPinWindows.window p t xs w

theorem graph_iff (ct : t.Closed) : graphReports t g k xs w ↔ reports t g k xs w :=
  or_congr (HistoricalPinWindows.reports_iff ct) (exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr_right fun _ => HistoricalPinWindows.window_iff ct)

private theorem same :
    ReachablePortAgreement.Same (reader graphReports) (reader reports) ReachableSourceReference.closedInputs := by
  intro s d
  change SourceTableSemantics.Justifies _ _ _ _ _ d ↔ SourceTableSemantics.Justifies _ _ _ _ _ d
  unfold SourceTableSemantics.Justifies reader
  simp only [graph_iff s.allowed]

theorem contract_iff (obs : ReferenceObservation) :
    CompleteKeySpecification.Contract graphReports obs ↔ CompleteKeySpecification.Contract reports obs := by
  rw [← CompleteKeySpecification.specification,← CompleteKeySpecification.specification]
  exact exists_congr fun _ => ReachablePortAgreement.reference same

theorem implementation_iff (o : Oracle) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    (ReachableSourceReference.Represents (reader graphReports) ReachableSourceReference.closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader graphReports)) o B I phys F obs) ↔
    (ReachableSourceReference.Represents (reader reports) ReachableSourceReference.closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader reports)) o B I phys F obs) :=
  ReachablePortAgreement.implementation same

end S8S10.PortOrigin.FinitePortCompletion
