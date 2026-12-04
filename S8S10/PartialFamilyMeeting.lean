import S8S10.PartialFamilyPortCut
import S8S10.FamilyPortReference
import S8S10.GeneralPortSnapshots

namespace S8S10.PortOrigin.PartialFamilyMeeting

open PartialFamilyPortCut (program cuts closed)
open ProducerBindingTransport (key)
open PortHistory (sourceRead History)
open SourceReportSchedules (Selects reader)
open Schedule (Trace)
open PositiveReportSupport (confirmed)
open FiniteSourceHistory (initial run)

abbrev D := PortHistoryDecoder.decode
abbrev seed := refInit (fun _ => true) program
def meeting := Nat.repeat (ReferenceDriver.tick FrontCopyFanHistory.compareRequests) 4 seed
def name := (key meeting 10 11).get (by decide +kernel)
def plan := (D seed.net name).get (by decide +kernel)
theorem named : key meeting 10 11 = some name := (Option.some_get _).symm
theorem parsed : D seed.net name = some plan := (Option.some_get _).symm

/-- Before this live pair, only ordinary interactions have occurred. Hence
    the choice of the two readers does not affect its reachability. -/
theorem reached (R : SourceTableSemantics.Reader) :
    Trace (SourceTableSemantics.Fires R program) meeting.past.reverse seed meeting ∧
    meeting.past.length = 4 ∧ HistoryOracle.LiveFan meeting 10 11 := by
  obtain ⟨_,p⟩ := ReferenceDriver.repeat_prefix FrontCopyFanHistory.compareRequests 4 seed
  obtain ⟨fs,path,_⟩ := p.labels
  change Trace _ fs seed meeting at path
  have back : meeting.past = fs.reverse := by simpa [seed,refInit] using FixedReference.past_of_trace path
  have tr : Trace _ meeting.past.reverse seed meeting := (show meeting.past.reverse = fs by simp [back]).symm ▸ path
  refine ⟨SourceTableSemantics.realize tr ?_,by decide +kernel⟩
  intro c mem
  have empty : TraceSourceJoin.contacts [] meeting.past.reverse = [] := rfl
  exact (List.not_mem_nil (empty ▸ mem)).elim

def short := (run (initial program) cuts).get (by decide +kernel)
def long := (run (initial program) (cuts ++ [[.arg]])).get (by decide +kernel)
def rows (s : Development.Marked) := (GeneralPortSnapshots.atState program s plan).visible

private theorem source_snapshot (legal : run (initial t) xs = some s) (q : PortHistory.Plan)
    (got : D g k = some q) : PortHistorySelection.raw D t g k xs (GeneralPortSnapshots.atState t s q).visible := by
  have all_ (u : PortHistory.Plan) : ∃ h : History t u xs s, h.read (sourceRead t) = GeneralPortSnapshots.atState t s u := by
    induction u with
    | start w => exact ⟨.start w legal,rfl⟩
    | cross past b w ih =>
      obtain ⟨h,old⟩ := ih
      have grown : ∃ next : History t (.cross past b w) (xs ++ []) s, next.read (sourceRead t) =
          GeneralPortSnapshots.atState t s (.cross past b w) :=
        ⟨h.cross b w (ds := []) rfl,by simp only [History.read,sourceRead,GeneralPortSnapshots.atState,old]⟩
      exact Eq.mp (congrArg (fun ds => ∃ h : History t (.cross past b w) ds s,
        h.read (sourceRead t) = GeneralPortSnapshots.atState t s (.cross past b w)) (List.append_nil xs)) grown
  obtain ⟨h,read⟩ := all_ q
  exact ⟨q,s,got,h,.inl (congrArg PortHistory.Table.visible read).symm⟩

theorem earlier : PortHistorySelection.raw D program seed.net name cuts (rows short) ∧
    BindingChoice.select (rows short) = some true ∧
    ∀ w, ¬ ActualPortReports.raw D program seed.net name cuts w :=
  ⟨source_snapshot (s := short) (Option.some_get _).symm plan parsed,by decide +kernel,fun _ => PartialFamilyPortCut.not_report⟩

theorem later : ActualPortReports.raw D program seed.net name (cuts ++ [[.arg]]) (rows long) ∧
    BindingChoice.select (rows long) = some true ∧ rows short ≠ rows long := by
  have ran : run (initial program) (cuts ++ [[.arg]]) = some long := (Option.some_get _).symm
  obtain ⟨g,ss,a,x,p,ps⟩ := LampingExactFamilyReplay.point closed PartialFamilyPortCut.completed ran
  refine ⟨ps ▸ ActualPortReports.snapshot p closed plan parsed,by decide +kernel,?_⟩
  intro eq
  let entries := fun rs : FanJointWitness.Cells => [false,true].flatMap (fun i => [false,true].map (rs i))
  have different : entries (rows short) ≠ entries (rows long) := by decide +kernel
  exact different (congrArg entries eq)

/-- The partial report and a complete-family report contain different
    marks, and only the latter script can be a graph checkpoint. Yet both
    full reference readers uniquely select ANN at the same native key. -/
theorem decision (d : Bool) :
    (Selects (confirmed (PortHistorySelection.raw D)) program seed.net name d ↔ d = true) ∧
    (Selects (confirmed (ActualPortReports.raw D)) program seed.net name d ↔ d = true) := by
  have source : Selects (confirmed (PortHistorySelection.raw D)) program seed.net name true :=
    PositiveReportSupport.ann_iff.mpr ⟨⟨cuts,_,earlier.1,earlier.2.1⟩,GeneralPortSnapshots.no_cross (by decide +kernel)⟩
  have graph := ActualPortReports.confirm closed source ⟨_,_,later.1,later.2.1⟩
  exact ⟨⟨fun hit => PositiveReportSupport.consistent _ hit source,fun e => e ▸ source⟩,
    ⟨fun hit => PositiveReportSupport.consistent _ hit graph,fun e => e ▸ graph⟩⟩

end S8S10.PortOrigin.PartialFamilyMeeting

