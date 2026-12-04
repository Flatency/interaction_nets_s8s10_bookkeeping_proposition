import S8S10.FanProducerPorts
import S8S10.CopyChainTrace
import S8S10.FiniteSourceHistory

namespace S8S10.PortOrigin.FanProducerExample

open FanResidualReplay
open Lineage.Orders (Site)
open FanChainTrace (Event Path Kept Routed)

/- In the left arm of λh. h L R, L substitutes λy. y y into both calls x I.
   The right arm R supplies an independent pending copy of I. -/
private def ident : Term := .lam (.var 0)
private def twice : Term := .lam (.app (.var 0) (.var 0))
private def useX : Term := .app (.var 0) ident
private def work : Term := .app (.lam (.app (.app (.var 1) useX) useX)) twice
private def source : Term := .lam (.app (.app (.var 0) work) (.app twice ident))

private def workAddr : Source.Addr := [.body,.fn,.arg]
private def history := [workAddr,workAddr ++ [.fn,.arg],workAddr ++ [.arg]]
private def observed := FiniteSourceHistory.run (Development.run source []) history
private def input : Lineage.Input := ⟨source,.port 0 0,compileRoot (fun _ => true) source,
  (observed.map (Development.collect [])).getD []⟩
private def initial : RefState := ⟨input.net,[]⟩

private def betas : List Trace.Move := [⟨5,4,.lam,.app⟩,⟨17,16,.lam,.app⟩]
private def ready := Trace.runScript initial betas
private def a : Site := ⟨13,12,.lam,.dupNeg⟩
private def b : Site := ⟨24,15,.dupPos,.dupNeg⟩
private def c : Site := ⟨20,19,.lam,.dupNeg⟩
private def b' : Site := ⟨28,15,.dupPos,.dupNeg⟩
private def bc : Window := ⟨[a],b,c,[]⟩
private def ac : Window := ⟨[],a,c,[b]⟩
private def leftSites := [a,b,c]
private def rightSites := [c,a,b']
private def leftEnd := endpoint input ready leftSites
private def rightEnd := endpoint input ready rightSites
private def afterA := a.after input ready
private def afterC := c.after input ready
private def afterCA := a.after input afterC

private def lamBirth (r : RefState) := CopyChainTrace.spreadEvent (a.frame input r) .pos
private def commBirth (s : Site) (r : RefState) : Event := ⟨s.frame input r,⟨.pos,0,2,.pos⟩⟩
private def leftEvents := [lamBirth ready,commBirth b afterA]
private def rightEvents := [lamBirth afterC,commBirth b' afterCA]

set_option maxRecDepth 20000

/-- Three legal source contractions supply the reference rows used at the COMM. -/
theorem source_observation : ∃ m, observed = some m ∧
    FiniteSourceHistory.Reach (Development.run source []) m ∧ input.rows = Development.collect [] m := by
  have found : observed.isSome := by decide +kernel
  obtain ⟨m,eq⟩ := Option.isSome_iff_exists.mp found
  exact ⟨m,eq,FiniteSourceHistory.reach_of_run eq,by simp [input,eq]⟩

private theorem legal : Run input ready leftSites leftEnd := by
  have first : Enabled input ready a :=
    ⟨by unfold ActiveAt Net.HasWire; decide +kernel,rfl,.inr rfl⟩
  have second : Enabled input afterA b :=
    ⟨by unfold ActiveAt Net.HasWire; decide +kernel,rfl,.inl ⟨rfl,by decide +kernel⟩⟩
  have third : Enabled input (b.after input afterA) c :=
    ⟨by unfold ActiveAt Net.HasWire; decide +kernel,rfl,.inr rfl⟩
  exact ((Run.nil.snoc first).snoc second).snoc third

private theorem edits : Exchanges input ready leftSites [bc,ac] rightSites :=
  .cons (w := bc) (by constructor <;> decide +kernel)
    (.cons (w := ac) (by constructor <;> decide +kernel) .nil)

private theorem pre : Schedule.Steps (RefStep (fun _ _ _ => false)) 2 initial ready :=
  Trace.script_reachable _ initial betas (by decide +kernel)

private theorem regular : FanNativeWires.Regular ready.net :=
  FanNativeWires.Regular.of_wellFormed (show ready.net.WellFormed nativeSignature [.neg] by decide +kernel)

open FanPathSquare (Sample sample Observed)

private def leftRows := [sample input ready.past (lamBirth ready),sample input afterA.past (commBirth b afterA)]

private theorem seen_left : Observed input ready.past leftEnd.past ⟨12,.neg⟩ ⟨28,.pos⟩ leftEvents leftRows := by
  have l : Routed (lamBirth ready) := CopyChainTrace.spread_routed rfl rfl .pos
  have m : Routed (commBirth b afterA) := by
    refine ⟨rfl,by decide,_,rfl,by decide,?_⟩
    unfold Net.HasWire
    decide +kernel
  have last : Kept (c.frame input (b.after input afterA)) ⟨28,.pos⟩ :=
    ⟨by decide +kernel,by decide,by decide⟩
  exact (((Observed.nil (past := ready.past)).fire l).fire m).wait last

/-- Locate an independently observed sample in the actual log. The selector
    specifies the socket and both fan polarities; the lookup inspects both parents. -/
private def occurrences (row : Sample) : List Frame → List Event
  | [] => []
  | f::past =>
    let e : Event := ⟨f,row.route⟩
    let r := sample input past e
    if r.action == row.action && r.positive == row.positive && r.negative == row.negative then
      e::occurrences row past
    else occurrences row past

private theorem occurs {e : Event} (read : sample input past e = row) (later : List Frame) :
    e ∈ occurrences row (later ++ e.frame :: past) := by
  subst row
  induction later with
  | nil =>
    cases e
    simp [occurrences,sample]
  | cons f later ih =>
    simp only [List.cons_append,occurrences]
    split
    · exact List.mem_cons_of_mem _ ih
    · exact ih

private instance : DecidableEq Frame := fun x y =>
  if h : x.before = y.before ∧ x.positiveId = y.positiveId ∧ x.negativeId = y.negativeId ∧ x.action = y.action then
    isTrue (by cases x; cases y; simpa using h)
  else isFalse (by rintro rfl; exact h ⟨rfl,rfl,rfl,rfl⟩)

private instance : DecidableEq Event := fun x y =>
  if h : x.frame = y.frame ∧ x.route = y.route then isTrue (by cases x; cases y; simpa using h)
  else isFalse (by rintro rfl; exact h ⟨rfl,rfl⟩)

/-- In the exchanged schedule each of the two left-hand samples locates
    exactly one occurrence; the other λ copy has different source parents. -/
private theorem known (i : Fin 2) : occurrences leftRows[i] rightEnd.past = [rightEvents[i]] := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> decide +kernel

private theorem right_identified (h : FiniteAgreement input ready [bc,ac] ready.past
    ⟨12,.neg⟩ ⟨28,.pos⟩ leftEnd rightEnd leftEvents fs) : fs = rightEvents := by
  obtain ⟨rows,l,r⟩ := h.reads
  obtain rfl := observations_unique l seen_left
  have len : fs.length = 2 := (sample_count r).symm
  apply List.ext_getElem (by simpa only [rightEvents,List.length_cons,List.length_nil] using len)
  intro i hi hj
  let idx : Fin 2 := ⟨i,by omega⟩
  obtain ⟨row,later,past,atIdx,eq,_,_,read⟩ := locate_index r i hi
  have hit := occurs read later
  rw [← eq] at hit
  have value : leftRows[idx] = row := by
    have bound : i < leftRows.length := by change i < 2; omega
    simpa only [List.getElem?_eq_getElem bound,Option.some.injEq] using atIdx
  rw [← value,known idx] at hit
  exact List.mem_singleton.mp hit

/-- Interchange B with C and then A with C. A copies the lambda and B consumes
    its new positive fan in a COMM. Both producer occurrences and output slots
    are identified explicitly in the two traces. -/
theorem two_producers :
    FiniteAgreement input ready [bc,ac] ready.past ⟨12,.neg⟩ ⟨28,.pos⟩ leftEnd rightEnd leftEvents rightEvents ∧
    ∀ (i : Fin 2), BirthAgreement input ready leftSites rightSites leftEnd rightEnd
      ⟨12,.neg⟩ leftEvents rightEvents i (by exact i.isLt) := by
  obtain ⟨right,_⟩ := finite_exchange pre regular edits legal
  obtain ⟨fs,agree,ports⟩ := finite_exchange_producer_ports pre regular edits legal right seen_left.path
  obtain rfl := right_identified agree
  exact ⟨agree,fun i => ports i i.isLt⟩

/-- The two selected output names change under the exchanges, including the
    first fan that was already consumed before the end of the trace. -/
theorem producer_addresses :
    leftEvents.map (fun e => e.output.id) = [24,28] ∧ rightEvents.map (fun e => e.output.id) = [28,32] ∧
    (residualCell input ready [bc] ⟨28,.pos⟩).id = 32 ∧ (residualCell input ready [bc,ac] ⟨28,.pos⟩).id = 32 := by
  decide +kernel

end S8S10.PortOrigin.FanProducerExample
