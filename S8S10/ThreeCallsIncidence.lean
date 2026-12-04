import S8S10.GroupedIncidenceReport
import S8S10.OmegaEagerReaderGap

namespace S8S10.PortOrigin.ThreeCallsIncidence

open FrontCopyFanHistory (compareRequests)
open Schedule (Trace Steps)
open SourceTableSemantics (Fires Justifies)
open ProducerBindingTransport (key)
open GroupedIncidenceReport (MissingPin extended)

abbrev identity : Term := .lam (.var 0)
def term : Term := .app (.lam (.app (.var 0) (.app (.var 0) (.app (.var 0) identity)))) ReferenceExamples.dupTerm

theorem closed : term.Closed := by simp [term,identity,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

/-- Normalize the three calls from the inside. Each D I takes two betas. -/
theorem normal : term.NormalFormOf identity := by
  let ps : List Source.Addr := [[],[.arg,.arg],[.arg,.arg],[.arg],[.arg],[],[]]
  have ok : (FiniteSourceHistory.run (FiniteSourceHistory.initial term) ps).map Development.Marked.erase = some identity :=
    by decide +kernel
  obtain ⟨s,ran,eq⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨by simpa only [FiniteSourceHistory.initial_erase,eq] using (FiniteSourceHistory.reach_of_run ran).erase,rfl⟩

def place (eager : Bool) : Placement := fun _ => eager
def length (eager : Bool) := if eager then 2 else 4
def pos (eager : Bool) := if eager then 14 else 18
def seed (e : Bool) := refInit (place e) term
def site (e : Bool) := Nat.repeat (ReferenceDriver.tick compareRequests) (length e) (seed e)
abbrev frames (e : Bool) := (site e).past.reverse

theorem frozen : place false = allLAPP := rfl

theorem native (e : Bool) : Trace (RefFire compareRequests) (frames e) (seed e) (site e) := by
  obtain ⟨k,path⟩ := ReferenceDriver.repeat_prefix compareRequests (length e) (seed e)
  change Steps (RefStep compareRequests) k (seed e) (site e) at path
  obtain ⟨fs,tr,_⟩ := path.labels
  have hist : (site e).past = fs.reverse := by simpa [seed,refInit] using FixedReference.past_of_trace tr
  simpa only [frames,hist,List.reverse_reverse] using tr

theorem no_earlier_choice (e : Bool) : (frames e).length = length e ∧ TraceSourceJoin.contacts [] (frames e) = [] := by
  cases e <;> constructor <;> rfl

theorem strict (e : Bool) (R : SourceTableSemantics.Reader) : Trace (Fires R term) (frames e) (seed e) (site e) := by
  apply SourceTableSemantics.realize (native e)
  simp [SourceTableSemantics.Explained,seed,refInit,(no_earlier_choice e).2]

theorem waiting (e : Bool) : HistoryOracle.LiveFan (site e) (pos e) 11 := by cases e <;> decide +kernel

private def name (e : Bool) := (key (site e) (pos e) 11).get (by cases e <;> decide +kernel)

theorem gap (e : Bool) : MissingPin (site e) (pos e) 11 := by
  have named : key (site e) (pos e) 11 = some (name e) := (Option.some_get _).symm
  refine ⟨⟨name e,named,?_,?_⟩,name e,named,false,.inr ?_⟩ <;> cases e <;> decide +kernel

/-- Positive sides contain respectively one and two uses of f. The fork
    inside D has one use of x on each side in both placements. -/
theorem groups (e i : Bool) :
    ((LampingForkIncidence.pin (site e) (pos e) .dupPos i).map (fun s => s.group.length) = some (if i then 2 else 1)) ∧
    ((LampingForkIncidence.pin (site e) 11 .dupNeg i).map (fun s => s.group.length) = some 1) := by
  cases e <;> cases i <;> decide +kernel

theorem no_singleton_selector {P : SourceDecisionView.Inputs} (allowed : P (place e) term) :
    ¬ ∃ o, ReachableSourceReference.Admitted DynamicCopyExtension.reader P o := by
  rintro ⟨o,within⟩
  have tr := OmegaEagerReaderGap.replay_forced within allowed (native e) .nil (by
    change ∀ c ∈ TraceSourceJoin.contacts [] (frames e), _
    rw [(no_earlier_choice e).2]; simp)
  obtain ⟨ps,rows,read,_⟩ := ReachableSourceReference.admitted_iff.mp within allowed tr.steps (waiting e)
  exact (gap e).no_previous read

theorem restored (e : Bool) :
    (∀ d, Justifies extended term (site e) (pos e) 11 d ↔ d = false) ∧
    ∃ ps out, extended term (site e) (pos e) 11 ps out ∧ LampingMarkedWireCheck.Checked term ps out ∧
      (∀ i j, BindingChoice.binding out i j) ∧
      ∀ qs other, extended term (site e) (pos e) 11 qs other ↔ qs = ps ∧ other = out := by
  have seen : (SpreadCopyCrossing.locate (site e) (pos e) 11).isSome = true := by cases e <;> decide +kernel
  obtain ⟨m,hit⟩ := Option.isSome_iff_exists.mp seen
  obtain ⟨u,_,rows,comm,checked⟩ := GroupedIncidenceReport.crossing closed (native e).steps hit
  have law (ps out) := (GroupedIncidenceReport.at_gap (t := term) (ps := ps) (out := out) (gap e)).trans (rows ps out)
  have full := (law _ _).mpr ⟨rfl,rfl⟩
  constructor
  · intro d
    constructor
    · rintro ⟨ps,out,read,sel⟩
      obtain ⟨_,rfl⟩ := (law _ _).mp read
      exact Option.some.inj (sel.symm.trans comm)
    · rintro rfl; exact ⟨_,_,full,comm⟩
  · refine ⟨_,_,full,checked,?_,law⟩
    have keep := ((BindingChoice.select_eq_some_iff ..).mp comm).2 false |>.mpr rfl
    exact fun i j => (keep i j).mp (Patch.supports_comm ..)

private def located (e : Bool) := (SpreadCopyCrossing.locate (site e) (pos e) 11).get
  (by cases e <;> decide +kernel)

set_option maxHeartbeats 800000 in
/-- Even the addresses and dynamic marks in the four lists are identical
    for the two translations. The graph node numbers need not coincide. -/
theorem same_report : extended term (site true) (pos true) 11 = extended term (site false) (pos false) 11 := by
  have atSite (e : Bool) :=
    GroupedIncidenceReport.crossing closed (native e).steps
      (show SpreadCopyCrossing.locate (site e) (pos e) 11 = some (located e) from (Option.some_get _).symm)
  obtain ⟨u,fire,l,_,_⟩ := atSite true
  obtain ⟨v,fired,h,_,_⟩ := atSite false
  have w : GroupedIncidenceReport.Window.ofCrossing (located true) =
      GroupedIncidenceReport.Window.ofCrossing (located false) := by decide +kernel
  change FiniteSourceHistory.step _ (GroupedIncidenceReport.Window.ofCrossing (located true)).cut = some u at fire
  rw [w] at fire
  cases Option.some.inj (fired.symm.trans fire)
  have posPins : LampingForkIncidence.pin (site true) (pos true) .dupPos =
      LampingForkIncidence.pin (site false) (pos false) .dupPos := by funext i; cases i <;> decide +kernel
  have negPins : LampingForkIncidence.pin (site true) 11 .dupNeg =
      LampingForkIncidence.pin (site false) 11 .dupNeg := by funext i; cases i <;> decide +kernel
  funext ps out
  apply propext
  rw [GroupedIncidenceReport.at_gap (gap true), GroupedIncidenceReport.at_gap (gap false),l,h,w]
  unfold GroupedIncidenceReport.Window.table
  rw [GroupedIncidenceReport.rows_of_pins posPins negPins]

end S8S10.PortOrigin.ThreeCallsIncidence
