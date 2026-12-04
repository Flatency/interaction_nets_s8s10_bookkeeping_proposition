import S8S10.GroupedSocketSingleton
import S8S10.SocketRowBindings
import S8S10.DeepForkExample

namespace S8S10.PortOrigin.GroupedSocketExamples

open GroupedLambdaSockets (Sockets fromKey At locate read reports cells)
open Development (Mark Marked)
open FiniteSourceHistory (initial run check)
open ProducerBindingTransport (key)
open Source (Addr)
open LambdaSocketRows (Answer marks)
open SourceReportSchedules (reader)
open SourceTableSemantics (Justifies)

def body3 : Term := .lam (.app (.app (.app (.var 0) (.var 1)) (.var 1)) (.var 1))
def rectangle : Term := .app (.lam body3) Source.wTerm
def start := refInit Source.openPlace rectangle
theorem closed : rectangle.Closed := by
  change Term.Closed (.app (.lam body3) (.lam (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 1)))))
  simp [Term.Closed,Term.Scoped,body3]
def script (alt : Bool) : List Trace.Move := if alt then
  [⟨11,10,.lam,.app⟩,⟨14,13,.lam,.dupNeg⟩,⟨1,0,.lapp,.nfrcNeg⟩,⟨2,20,.lam,.app⟩,⟨9,7,.lam,.dupNeg⟩]
  else [⟨1,0,.lapp,.nfrcNeg⟩,⟨2,16,.lam,.app⟩,⟨11,10,.lam,.app⟩,⟨9,7,.lam,.dupNeg⟩,⟨14,13,.lam,.dupNeg⟩]
def meeting (alt : Bool) := Trace.runScript start (script alt)
def pos (alt : Bool) := if alt then 24 else 20
def neg (alt : Bool) := if alt then 19 else 25
theorem reached (o : Oracle) (alt : Bool) : Schedule.Steps (RefStep o) 5 start (meeting alt) :=
  by
    have legal : Trace.scriptOK start (script alt) = true := by cases alt <;> decide +kernel
    have proof := Trace.script_reachable o start (script alt) legal
    cases alt <;> exact proof
private instance (g : Net Tag) (p n : Nat) : Decidable (ActiveAt nativeSignature g p n .dupPos .dupNeg) := by
  unfold ActiveAt Net.HasWire; infer_instance
theorem active (alt : Bool) : ActiveAt nativeSignature (meeting alt).net (pos alt) (neg alt) .dupPos .dupNeg := by
  cases alt <;> decide +kernel

inductive Site | threeTop | threeChild | fiveTop | fiveMiddle | fiveChild | grid deriving DecidableEq, Repr

def Site.term : Site → Term
  | .threeTop | .threeChild => ThreeUseLocalDomain.source
  | .grid => rectangle
  | _ => DeepForkExample.source
def Site.contact : Site → RefState × Nat × Nat
  | .threeTop => (ThreeUseResidualBindings.delayed,12,13)
  | .threeChild => (ThreeUseResidualBindings.lowerState,20,21)
  | .fiveTop => (DeepForkExample.firstMeeting,14,15)
  | .fiveMiddle => (DeepForkExample.secondMeeting,18,19)
  | .fiveChild => (DeepForkExample.meeting,22,23)
  | .grid => (meeting false,pos false,neg false)
def Site.initialNet (z : Site) := z.contact.1.initialNet
def Site.lookup (z : Site) := key z.contact.1 z.contact.2.1 z.contact.2.2
def Site.id (z : Site) := z.lookup.get (by cases z <;> decide +kernel)
def Site.tickets (z : Site) := (fromKey z.initialNet z.id).get (by cases z <;> decide +kernel)
theorem native (z : Site) : fromKey z.initialNet z.id = some z.tickets := (Option.some_get _).symm

def Site.sizes : Site → Branches Nat
  | .fiveTop => ⟨2,3⟩
  | .threeTop | .fiveMiddle | .grid => ⟨1,2⟩
  | .threeChild | .fiveChild => ⟨1,1⟩

/-- The earlier singleton decoder rejects each of the six real contacts.
    A child has singleton arms but still has a grouped parent in its history. -/
theorem strict_extension (z : Site) :
    SocketRowHistory.fromKey z.initialNet z.id = none ∧
    z.tickets.positive.first.length = z.sizes.first ∧ z.tickets.positive.second.length = z.sizes.second := by
  cases z <;> decide +kernel

/-- These are the expected bindings checked *after* independent decoding
    and lexical reading. The grid may repeat its outer use in a copy word. -/
def wires (z : Site) (i j : Bool) : List (Mark × Mark) :=
  let k := z.tickets
  if z == .grid then (k.positive.get i).flatMap fun b => (k.negative.get j).map fun n =>
    (⟨n.origin ++ [.body],b.copies ++ n.copies⟩,b)
  else if i == j then (k.positive.get i).map fun b => (⟨b.origin ++ [.body],b.copies⟩,b) else []

def project (z : Site) (xs : List (Mark × Mark)) := if z == .grid then xs.map (fun (x,b) =>
  (SocketRowBindings.name x,SocketRowBindings.name b)) else xs

def inspect (t : Term) (k : Sockets) (test : Bool → Bool → List (Mark × Mark) → Bool) (s : Marked) :=
  [false,true].all fun i => (locate t s k i).all fun rs => (read rs s).any fun ans =>
    [false,true].all fun j => test i j (ans.flatMap (fun a => marks a j))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked (z : Site) :
    check (inspect z.term z.tickets (fun i j xs => project z xs == wires z i j)) 10 (initial z.term) = true := by
  cases z <;> decide +kernel

theorem row (z : Site) (hit : At z.term z.tickets xs i ans) (j : Bool) :
    project z (ans.flatMap (fun a => marks a j)) = wires z i j := by
  obtain ⟨_,_,s,rs,_,go,loc,seen⟩ := hit
  have ok := FiniteSourceHistory.check_sound (checked z) (FiniteSourceHistory.reach_of_run go)
  have col := List.all_eq_true.mp ok i (by cases i <;> simp)
  simp only [loc,Option.all_some,seen,Option.any_some] at col
  exact beq_iff_eq.mp (List.all_eq_true.mp col j (by cases j <;> simp))

theorem exact (z : Site) (observed : reports At z.term z.initialNet z.id xs out) (i j : Bool) :
    (out i j).map (project z) = some (wires z i j) := by
  obtain ⟨q,a,_,ticket,_,each,rfl⟩ := observed
  cases Option.some.inj (ticket.symm.trans (native z))
  exact congrArg some (row z (each i) j)

def d (z : Site) := z != .grid

theorem sizes (z : Site) (i j : Bool) : (wires z i j).length = if z == .grid || i == j then z.sizes.get i else 0 := by
  cases z <;> cases i <;> cases j <;> decide +kernel

theorem selects (z : Site) (observed : reports At z.term z.initialNet z.id xs out) : BindingChoice.select out = some (d z) := by
  have count_ (i j) : ∃ es, out i j = some es ∧ es.length = (wires z i j).length := by
    obtain ⟨es,got,eq⟩ := Option.map_eq_some_iff.mp (exact z observed i j)
    exact ⟨es,got,by by_cases grid : z = .grid <;> simpa [project,grid] using congrArg List.length eq⟩
  apply BindingChoice.select_by_occupancy
  · intro i j; obtain ⟨es,got,_⟩ := count_ i j; simp [got]
  · intro i j
    obtain ⟨es,got,len⟩ := count_ i j
    have eq : es.isEmpty = ((wires z i j).length == 0) := by rw [← len]; cases es <;> rfl
    simp only [BindingChoice.binding,got,Option.any_some,eq,sizes]
    cases z <;> cases i <;> cases j <;> decide

def Site.witness (z : Site) : List Addr := if z == .grid then [Source.innerRedex,[]] else [[]]

private theorem last (z : Site) (i : Bool) :
    ((run (initial z.term) z.witness).bind (fun s => (locate z.term s z.tickets i).bind (read · s))).isSome = true := by
  cases z <;> cases i <;> decide +kernel

theorem available (z : Site) : ∃ out, reports At z.term z.initialNet z.id z.witness out := by
  have one (i) := Option.isSome_iff_exists.mp (last z i)
  have each (i) : At z.term z.tickets z.witness i (one i).choose := by
    obtain ⟨s,go,rest⟩ := Option.bind_eq_some_iff.mp (one i).choose_spec
    obtain ⟨rs,loc,hit⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨z.witness,[],s,rs,by simp,go,loc,hit⟩
  obtain ⟨s,go,_⟩ := Option.bind_eq_some_iff.mp (one false).choose_spec
  exact ⟨_,_,_,s,native z,go,each,rfl⟩

theorem same_grid (alt : Bool) :
    key (meeting alt) (pos alt) (neg alt) = some Site.grid.id ∧ (meeting alt).initialNet = Site.grid.initialNet := by
  cases alt <;> decide +kernel

theorem site_choice (z : Site) (named : key r p n = some z.id) (start_ : r.initialNet = z.initialNet) :
    Justifies (reader (reports At)) z.term r p n bit ↔ bit = d z := by
  constructor
  · rintro ⟨_,_,⟨k,atK,report⟩,chosen⟩
    cases Option.some.inj (atK.symm.trans named)
    rw [start_] at report
    exact Option.some.inj (chosen.symm.trans (selects z report))
  · rintro rfl
    obtain ⟨out,report⟩ := available z
    exact ⟨_,_,⟨_,named,start_.symm ▸ report⟩,selects z report⟩

theorem grid_comm (alt : Bool) :
    Justifies (reader (reports At)) rectangle (meeting alt) (pos alt) (neg alt) bit ↔ bit = false :=
  site_choice .grid (same_grid alt).1 (same_grid alt).2

end S8S10.PortOrigin.GroupedSocketExamples
