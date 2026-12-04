import S8S10.OpenSourceTableCertificates
import S8S10.OpenCopyCoordinates
import S8S10.OnePrincipalCorrespondence
import S8S10.FrontCopySourceChoices
import S8S10.SourceTableCrossing
import S8S10.ExtendedSourceMachine

namespace S8S10.PortOrigin.OpenSourceTable

open Schedule (Steps)
open OpenLocalHistory (Exposes Window window expected)
open ProducerBindingTransport (key Same)
open FrontCopyFanHistory (compareRequests)
open RepeatedSource (markAt)
open SourceTableSemantics (Reader Compatible)

/-- Fetch the two raw marks from the saved syntax, following the variable's
    actual de Bruijn binder. The copy trails retain the source step order. -/
def marks (w : Window) (path : Source.Addr) : Option (Development.Mark × Development.Mark) := do
  let b ← Source.binderAt w.term.erase path
  return (← markAt w.term path, ← markAt w.term b)

def table (xs : List Source.Addr) (r : RefState) (p n : Nat) : FanJointWitness.Cells := fun i j => do
  let ws ← OpenHistoryMeeting.probe xs r p n i j
  ws.mapM fun wire => do
    let row ← OpenCopyCoordinates.branch Source.outerSite [wire.outerUse]
    marks (← window xs row) wire.occurrence

theorem entry (pre : Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) (seen : Exposes xs) (i j : Bool) :
    ∃ w m, window xs i = some w ∧ marks w (expected i j).occurrence = some m ∧
      table xs r p n i j = some [m] := by
  obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp (seen i)
  have coords := OpenCopyCoordinates.read_window hit j
  obtain ⟨b,bound,rest⟩ := Option.bind_eq_some_iff.mp coords
  obtain ⟨bm,binder,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨vm,variableMark,_⟩ := Option.bind_eq_some_iff.mp rest
  have both : marks w (expected i j).occurrence = some (vm,bm) := by simp [marks,bound,binder,variableMark]
  have branch : OpenCopyCoordinates.branch Source.outerSite [(expected i j).outerUse] = some i := by
    cases i <;> cases j <;> decide
  exact ⟨w,_,hit,both,by simp [table,OpenHistoryMeeting.physical_wires pre first live seen,branch,hit,both]⟩

theorem selects (pre : Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) (seen : Exposes xs) :
    BindingChoice.select (table xs r p n) = some false := by
  apply BindingChoice.select_by_occupancy
  · intro i j
    obtain ⟨_,_,_,_,cell⟩ := entry pre first live seen i j
    simp [cell]
  · intro i j
    obtain ⟨_,_,_,_,cell⟩ := entry pre first live seen i j
    simp [BindingChoice.binding,cell,Patch.supports_comm]

private abbrev canonical := Trace.openMeet
private abbrev canonicalTable (xs : List Source.Addr) := table xs canonical 18 23

private theorem closed : Source.openSource.Closed :=
  (no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)

/-- Recognize the residual by both producing interactions and their output
    sockets. A source script is admitted on exposure of its lambda shells. -/
def Read : Reader := fun t r p n xs rows =>
  t = Source.openSource ∧ r.initialNet = Trace.openStart.net ∧ HistoryOracle.LiveFan r p n ∧
  Same r p n canonical 18 23 ∧ Exposes xs ∧ rows = canonicalTable xs

theorem compatible : Compatible Read where
  agrees ct pre h pick := by
    obtain ⟨rfl,base,live,⟨k,left,right⟩,seen,rfl⟩ := h
    have startNet := (RefState.initialNet_of_steps pre).symm.trans base
    have start : refInit _ Source.openSource = Trace.openStart := congrArg (fun g => RefState.mk g []) startNet
    have reached := start ▸ pre
    have same := (OnePrincipalCorrespondence.waiting (side := .pos) (A := Source.openPlace) closed reached
      (Trace.open_reachable compareRequests) live Trace.open_active
      (ProducerBindingTransport.key_iff.mp left).1 (ProducerBindingTransport.key_iff.mp right).1).2
    have selected := selects (Trace.open_reachable compareRequests) Trace.open_no_earlier Trace.open_active seen
    exact same.trans ((FrontCopySourceChoices.first_open (Trace.open_reachable compareRequests)
      Trace.open_no_earlier Trace.open_active).trans (Option.some.inj (selected.symm.trans pick)))
  named _ _ h _ := by
    obtain ⟨_,_,_,⟨_,atPair,_⟩,_,_⟩ := h
    simp [atPair]
  transport _ pre post _ live pos neg h := by
    obtain ⟨t,base,_,⟨k,left,right⟩,seen,rows⟩ := h
    have both := ProducerBindingTransport.key_iff.mp left
    exact ⟨t,(RefState.initialNet_of_steps post).trans ((RefState.initialNet_of_steps pre).symm.trans base),
      live,⟨k,ProducerBindingTransport.key_iff.mpr ⟨pos.symm.trans both.1,neg.symm.trans both.2⟩,right⟩,seen,rows⟩

set_option maxRecDepth 100000 in
private theorem canonical_named : (key canonical 18 23).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem first_producers :
    First.check (fun r p n => key r p n == key canonical 18 23) 11 Trace.openStart = true :=
  Certificate.first_producers

theorem first_read (pre : Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) (seen : Exposes xs) : Read Source.openSource r p n xs (table xs r p n) := by
  have named := beq_iff_eq.mp (((First.check_sound first_producers o).at_first
    (First.before_of_history pre first) live).2)
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp canonical_named
  refine ⟨rfl,RefState.initialNet_of_steps pre,live,⟨k,named.trans hk,hk⟩,seen,?_⟩
  funext i j
  simp only [table,OpenHistoryMeeting.physical_wires pre first live seen,
    OpenHistoryMeeting.physical_wires (Trace.open_reachable compareRequests) Trace.open_no_earlier Trace.open_active seen]

/-- A program can use either the existing general source windows or the
    finite saved lambda windows of the open-copy example. -/
abbrev withOpen := SourceTableSemantics.union ExtendedSourceMachine.Read Read

theorem union_compatible : Compatible withOpen := ExtendedSourceMachine.compatible.union compatible

/-- Any physical scheduling of the first contact and any exposing source
    expansion furnish the COMM and its readback interval in the same reader
    that already covers the repeated-call example. -/
theorem first_crossing (pre : Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) (seen : Exposes xs) :
    Read Source.openSource r p n xs (table xs r p n) ∧
      ∃ f u, SourceTableCrossing.Crosses withOpen Source.openSource r p n false f u := by
  have read := first_read pre first live seen
  have ordinary {a b k} (tr : Steps (First.Before o) k a b) :
      ∃ fs, Schedule.Trace (SourceTableSemantics.Fires withOpen Source.openSource) fs a b := by
    induction tr with
    | nil => exact ⟨[],.nil⟩
    | cons step _ ih =>
      obtain ⟨off,f,edge⟩ := step
      obtain ⟨hs,tail⟩ := ih
      exact ⟨f :: hs,.cons (SourceTableSemantics.of_justified edge
        (fun d bit => (off _ _ (SourcePrefixReplay.fan_active edge bit)).elim)) tail⟩
  obtain ⟨fs,earlier⟩ := ordinary (First.before_of_history pre first)
  exact ⟨read,(SourceTableCrossing.crosses_iff union_compatible closed earlier live).mpr
    ⟨xs,_,Or.inr read,selects pre first live seen⟩⟩

end S8S10.PortOrigin.OpenSourceTable
