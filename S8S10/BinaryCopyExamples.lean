import S8S10.SocketRowHistory
import S8S10.RepeatedAllScheduleContacts
import S8S10.RepeatedRecognitionWitness
import S8S10.OpenSourceTable
import S8S10.RepeatedPortDescendants
namespace S8S10.PortOrigin.BinaryCopyExamples
open LambdaSocketRows (Sockets Row Answer locate now paths cells)
open FiniteSourceHistory (initial run check)
open Development (Mark Marked)
open Source (Addr)
def sides (f : Bool → Mark) : Branches Mark := ⟨f false,f true⟩
def openTickets : Sockets :=
  ⟨sides (fun i => ⟨Source.originalY,[Source.outerSite i]⟩),
   sides (fun j => ⟨Source.originalZ,[Source.innerSite j]⟩)⟩
def repTickets (c : Bool) : Sockets :=
  let axis := sides (RepeatedPortDescendants.lam c)
  ⟨axis,axis⟩
def agree (t : Term) (k : Sockets) (pred : Bool → Branches (List Addr)) (s : Marked) :=
  [false,true].all fun i => (locate t s k i).all fun row =>
    ((now row s).map paths) == some (pred i)
def repExpect (i : Bool) : Branches (List Addr) := if i then ⟨[],[[.body]]⟩ else ⟨[[.body]],[]⟩
def openExpect (_ : Bool) : Branches (List Addr) := ⟨[[.body]],[[.body]]⟩

open SocketRowHistory (At Later reports fromKey)
open ProducerBindingTransport (key)
open SourceReportSchedules (reader)
open SourceTableSemantics (Justifies)
open FiniteSourceHistory (Reach)

def Exposed (t : Term) (k : Sockets) (xs : List Addr) : Prop :=
  (∃ u, run (initial t) xs = some u) ∧ ∀ i, ∃ pre rest s row,
    xs = pre ++ rest ∧ run (initial t) pre = some s ∧ locate t s k i = some row

private theorem from_check (cert : check (agree t tickets pred) fuel (initial t) = true)
    (ran : run (initial t) pre = some s) (loc : locate t s tickets i = some row) :
    (now row s).map paths = some (pred i) := by
  have ok := FiniteSourceHistory.check_sound cert (FiniteSourceHistory.reach_of_run ran)
  have h := List.all_eq_true.mp ok i (by cases i <;> simp)
  simpa [loc] using h

theorem geometry (cert : check (agree t tickets pred) fuel (initial t) = true)
    (seen : At t tickets xs i a) : paths a = pred i := by
  obtain ⟨_,_,s,row,_,ran,loc,got⟩ := seen
  simpa [got] using from_check cert ran loc

theorem exists_iff (cert : check (agree t tickets pred) fuel (initial t) = true)
    (native : fromKey g k = some tickets) :
    (∃ rows, reports At t g k xs rows) ↔ Exposed t tickets xs := by
  constructor
  · rintro ⟨_,q,a,u,key_,ran,seen,_⟩
    cases Option.some.inj (key_.symm.trans native)
    refine ⟨⟨u,ran⟩,fun i => ?_⟩
    obtain ⟨pre,rest,s,row,eq,go,loc,_⟩ := seen i
    exact ⟨pre,rest,s,row,eq,go,loc⟩
  · rintro ⟨⟨u,ran⟩,each⟩
    have one (i : Bool) : ∃ a, At t tickets xs i a := by
      obtain ⟨pre,rest,s,row,eq,go,loc⟩ := each i
      obtain ⟨a,got,_⟩ := Option.map_eq_some_iff.mp (from_check cert go loc)
      exact ⟨a,pre,rest,s,row,eq,go,loc,got⟩
    exact ⟨_,tickets,(fun i => (one i).choose),u,native,ran,(fun i => (one i).choose_spec),rfl⟩

/-- A cell's support can be read on its relative source paths even when
    two legal scripts have differently ordered copy words. -/
theorem occupied (seen : paths a = b) : (!(LambdaSocketRows.marks a j).isEmpty) = !(b.get j).isEmpty := by
  cases seen
  cases j <;> simp [LambdaSocketRows.marks,paths,Branches.get]

theorem select_of (native : fromKey g k = some tickets)
    (cert : check (agree t tickets pred) fuel (initial t) = true)
    (support : ∀ i j, (!( (pred i).get j).isEmpty) = Patch.supports d i j)
    (report : reports At t g k xs rows) : BindingChoice.select rows = some d := by
  obtain ⟨q,a,_,key_,_,seen,rfl⟩ := report
  cases Option.some.inj (key_.symm.trans native)
  apply BindingChoice.select_by_occupancy
  · intro i j; rfl
  · intro i j
    have eq := (occupied (j := j) (geometry cert (seen i))).trans (support i j)
    change (!(LambdaSocketRows.marks (a i) j).isEmpty) = true ↔ _
    rw [eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem open_cert : check (agree Source.openSource openTickets openExpect) 12 (initial Source.openSource) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem repeated_cert (call : Bool) : check (agree RepeatedSource.source (repTickets call) repExpect) 7 (initial RepeatedSource.source) = true := by
  cases call <;> decide +kernel

def openKey := (key Trace.openMeet 18 23).get (by decide +kernel)
def repKey (c : Bool) := RepeatedAllScheduleContacts.producer (if c then 4 else 5)
theorem open_native : fromKey Trace.openStart.net openKey = some openTickets := by decide +kernel
theorem repeated_native (c : Bool) : fromKey RepeatedTrace.initial.net (repKey c) = some (repTickets c) := by
  cases c <;> decide +kernel

theorem open_select (hit : reports At Source.openSource Trace.openStart.net openKey xs rows) :
    BindingChoice.select rows = some false :=
  select_of open_native open_cert (fun i j => by cases i <;> cases j <;> decide) hit

theorem repeated_select (c : Bool) (hit : reports At RepeatedSource.source RepeatedTrace.initial.net (repKey c) xs rows) :
    BindingChoice.select rows = some true :=
  select_of (repeated_native c) (repeated_cert c) (fun i j => by cases i <;> cases j <;> decide) hit

end S8S10.PortOrigin.BinaryCopyExamples
