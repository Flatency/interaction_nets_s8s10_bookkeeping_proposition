import S8S10.BodyPlacementGap

namespace S8S10.PortOrigin.BodyPlacementAudit

open BodyPlacementGap (producer unsupported gate)
open GroupedSelfLive (src closed)
open ProducerBindingTransport (key)
open SourceTableSemantics (Fires Justifies)
open BodyReportExtension (meaning)
open SourceReportSchedules (reader)
open Schedule (Trace)

/-- Choose an enabled ordinary interaction by its two tags and the
    source object of its positive input. Skip it when it is absent. -/
abbrev Command := Tag × Tag × SocketCausality.Object

def script : List Command :=
  [(.lapp,.nfrcNeg,.application []),(.lam,.app,.lambda [.fn]),(.lam,.dupNeg,.lambda [.arg]),
   (.lam,.app,.lambda [.arg,.body,.fn]),(.lapp,.dupNeg,.application gate)]

private def ordinary : Oracle := fun _ _ _ => false
private def eligible (r : RefState) (e : Command) (m : PortOrigin.Trace.Move) : Bool :=
  (actionOf m.a m.b false).pairing.isNone && m.a == e.1 && m.b == e.2.1 &&
    SocketCausality.atNode r m.i m.a == some (.input e.2.2)

def advance (r : RefState) (e : Command) : RefState :=
  match (First.moves r.net).find? (eligible r e) with
  | some m => NativeCoverageTree.next ordinary r m
  | none => r

theorem advance_legal (R : SourceTableSemantics.Reader) (t : Term) (r : RefState) (e : Command) :
    ∃ fs, fs.length ≤ 1 ∧ Trace (Fires R t) fs r (advance r e) := by
  unfold advance
  split
  · rename_i m hit
    have mem := List.mem_of_find?_eq_some hit
    have quiet := List.find?_some hit
    simp only [eligible,Bool.and_eq_true,Option.isNone_iff_eq_none] at quiet
    refine ⟨[_],Nat.le_refl _,.cons (SourceTableSemantics.of_justified (NativeCoverageTree.next_fire mem) ?_) .nil⟩
    intro b paid
    change (actionOf m.a m.b false).pairing = some b at paid
    simp [quiet.1.1.1] at paid
  · exact ⟨[],by decide,.nil⟩

def finalState (A : Placement) := script.foldl advance (refInit A src)

theorem legal (R : SourceTableSemantics.Reader) (A : Placement) :
    ∃ fs, fs.length ≤ 5 ∧ Trace (Fires R src) fs (refInit A src) (finalState A) := by
  have go (cs : List Command) (r : RefState) : ∃ fs, fs.length ≤ cs.length ∧ Trace (Fires R src) fs r (cs.foldl advance r) := by
    induction cs generalizing r with
    | nil => exact ⟨[],by decide,.nil⟩
    | cons e es ih =>
      obtain ⟨xs,hx,one⟩ := advance_legal R src r e
      obtain ⟨ys,hy,rest⟩ := ih (advance r e)
      exact ⟨_,by simp only [List.length_append,List.length_cons]; omega,one.append rest⟩
  exact go script _

def found (r : RefState) : Bool := (First.moves r.net).any fun m =>
  m.a == .dupPos && m.b == .dupNeg && key r m.i m.j == some producer

theorem found_iff (r : RefState) : found r = true ↔
    ∃ p n, HistoryOracle.LiveFan r p n ∧ key r p n = some producer := by
  constructor
  · intro h
    obtain ⟨⟨p,n,a,b⟩,mem,test⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨⟨rfl,rfl⟩,id_⟩ := test
    exact ⟨p,n,(First.mem_moves ..).mp mem,id_⟩
  · rintro ⟨p,n,live,id_⟩
    exact List.any_eq_true.mpr ⟨⟨p,n,.dupPos,.dupNeg⟩,(First.mem_moves ..).mpr live,by simp [id_]⟩

def expected (A : Placement) : Bool := A [.arg,.body] && !(A gate)

theorem number : (AffinePlacements.markings src).length = 64 := rfl

private def test (m : List Source.Addr) :=
  let A := AffinePlacements.place m
  (found (finalState A) == expected A) && (!expected A || unsupported src (compileRoot A src) producer)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem audit : (AffinePlacements.markings src).all test = true := by decide +kernel

attribute [local irreducible] found finalState

private theorem finite_class {m} (mem : m ∈ AffinePlacements.markings src) :
    let A := AffinePlacements.place m
    found (finalState A) = expected A ∧ (expected A = true → unsupported src (compileRoot A src) producer = true) := by
  have h := List.all_eq_true.mp audit m mem
  unfold test at h
  dsimp only at h
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨beq_iff_eq.mp one,fun ok => (Bool.or_eq_true_iff.mp two).resolve_left (by simp [ok])⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem classification (A : Placement) : found (finalState A) = expected A ∧
    (expected A = true → unsupported src (compileRoot A src) producer = true) := by
  let m := (AffinePlacements.appPaths [] src).filter A
  obtain ⟨mem,eq⟩ := AffinePlacements.filtered_marking src A
  have at_ (p) (in_ : p ∈ AffinePlacements.appPaths [] src) : AffinePlacements.place m p = A p := by
    simp [m,AffinePlacements.place,in_]
  have e1 := at_ [.arg,.body] (by decide +kernel)
  have e2 := at_ gate (by decide +kernel)
  have condition : expected (AffinePlacements.place m) = expected A :=
    (congrArg (fun x => x && !(AffinePlacements.place m gate)) e1).trans (congrArg (fun y => A [.arg,.body] && !y) e2)
  have start : refInit (AffinePlacements.place m) src = refInit A src := congrArg (fun g => (⟨g,[]⟩ : RefState)) eq
  have stop : finalState (AffinePlacements.place m) = finalState A := by unfold finalState; rw [start]
  have result := finite_class (m := m) mem
  exact ⟨(congrArg found stop).symm.trans (result.1.trans condition),fun yes =>
    (congrArg (fun g => unsupported src g producer) eq).symm.trans (result.2 (condition.trans yes))⟩

/-- Exactly sixteen of the sixty-four input markings satisfy the two
    independent socket requirements. In each case the key is already
    live after at most five unconstrained ordinary interactions. -/
theorem count : ((AffinePlacements.markings src).filter fun m => expected (AffinePlacements.place m)).length = 16 := by
  decide +kernel

theorem gap (A : Placement) (marks : expected A = true) :
    ∃ fs p n, fs.length ≤ 5 ∧ Trace (Fires (reader meaning) src) fs (refInit A src) (finalState A) ∧
      HistoryOracle.LiveFan (finalState A) p n ∧ key (finalState A) p n = some producer ∧
      ∀ b, ¬ Justifies (reader meaning) src (finalState A) p n b := by
  obtain ⟨fs,len,path⟩ := legal (reader meaning) A
  obtain ⟨p,n,live,here⟩ := (found_iff _).mp ((classification A).1.trans marks)
  refine ⟨fs,p,n,len,path,live,here,fun b => ?_⟩
  rw [SharedInputGraphSpec.named _ here,DynamicCopyExtension.initial_on_trace path]
  exact BodyPlacementGap.no_choice closed (Readback.graphInput_compile A closed) ((classification A).2 marks)

end S8S10.PortOrigin.BodyPlacementAudit
