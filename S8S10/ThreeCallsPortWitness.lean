import S8S10.SourceSocketPins
import S8S10.RepresentativePortReplay

namespace S8S10.PortOrigin.ThreeCallsPortWitness

open Lamping
open ThreeCallsIncidence (term place)
open CopyScopeHistoryExamples (stopped)
open SourceSocketPins (pins check reader)
open RepresentativePortReplay (FamilyScript GraphWitness)
open FiniteSourceHistory (initial step)
open LampingProjection (encode)
open Source (Addr)
open Schedule (Trace)
open SourceTableSemantics (Fires)

def inner : Addr := [.arg,.arg]

private def first := (step (initial term) []).get (by decide)
private def second := (step first inner).get (by decide)

def script (nested : Bool) : List Addr := if nested then [[],inner] else [[]]

/-- The inner call is a complete singleton family after the outer substitution. -/
theorem scripts (nested : Bool) : FamilyScript term (script nested) := by
  have outer : step (initial term) [] = some first := (Option.some_get _).symm
  have b := LampingProjection.beta_at outer
  rw [FiniteSourceHistory.initial_erase] at b
  let h := (Lambda.ParallelHistory.nil (encode term)).append (.single (Lambda.singleContraction b))
  have whole : Lambda.CompleteDerivation h := .step (.nil _) (LampingProjection.initial_family b)
  cases nested with
  | false => exact ⟨_,h,whole,rfl⟩
  | true =>
    have atInner : step first inner = some second := (Option.some_get _).symm
    have next := LampingProjection.beta_at atInner
    let redex : Lambda.RedexOcc (encode first.erase) := ⟨_,next.redex⟩
    have family := LampingProjection.whole_of_familyAt h redex
      (members := [[.arg,.arg]]) (by rfl) (Lambda.singleContraction next)
    exact ⟨_,h.append (.single (Lambda.singleContraction next)),.step whole family,rfl⟩

private def tests : List SourceSocketPins.Test := [([],[]),([[]],inner)]

private def decoded (m : PortOrigin.Trace.Move) := do
  let k ← ProducerBindingTransport.key stopped m.i m.j
  pins term stopped.initialNet k

private def inspectMove (m : PortOrigin.Trace.Move) := (decoded m).any fun p =>
  (check term p [] [] || check term p [[]] inner) && BindingChoice.select p.cells == some true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : (First.moves stopped.net).all inspectMove = true := by decide +kernel

/-- A single complete-family graph history suffices at each actual site.
    All source exposures of that same key, even on another native prefix,
    agree with the representative. Native IDs are used only to find a
    site in the chosen graph, never to compare the two prefixes. -/
theorem at_each (m : PortOrigin.Trace.Move) (enabled : m ∈ First.moves stopped.net) :
    ∃ k p nested, ProducerBindingTransport.key stopped m.i m.j = some k ∧
      pins term stopped.initialNet k = some p ∧ GraphWitness term p (script nested) ∧
      reader term stopped m.i m.j (script nested) p.cells ∧ BindingChoice.select p.cells = some true ∧
      ∀ r i j, r.initialNet = stopped.initialNet → ProducerBindingTransport.key r i j = some k →
        ∀ ys out, reader term r i j ys out ↔ CopyScopeHistory.developed p term ys out := by
  have test := List.all_eq_true.mp checked m enabled
  unfold inspectMove at test
  cases loc : decoded m with
  | none => simp [loc] at test
  | some p =>
    obtain ⟨ok,bit⟩ := Bool.and_eq_true_iff.mp (by simpa only [loc,Option.any_some] using test)
    obtain ⟨k,id_,atPins⟩ := Option.bind_eq_some_iff.mp loc
    have range : ∃ b, CopyScopeHistory.developed p term (script b) p.cells := by
      rcases Bool.or_eq_true_iff.mp ok with l|h
      · exact ⟨false,SourceSocketPins.witnessed (pre := []) l⟩
      · exact ⟨true,SourceSocketPins.witnessed (pre := [[]]) h⟩
    obtain ⟨b,dev⟩ := range
    refine ⟨k,p,b,id_,atPins,RepresentativePortReplay.of_one_script ThreeCallsIncidence.closed (scripts b) dev,
      ⟨k,id_,p,atPins,dev⟩,beq_iff_eq.mp bit,?_⟩
    intro r i j base same ys out
    constructor
    · rintro ⟨k',eq,q,atQ,w⟩
      cases Option.some.inj (eq.symm.trans same)
      cases Option.some.inj ((base ▸ atQ).symm.trans atPins)
      exact w
    · exact fun w => ⟨k,same,p,base.symm ▸ atPins,w⟩

/-- What distinguishes the three sites even though all select ANN: number
    of actual lexical wires in each cell, positive arm first. -/
def counts (m : PortOrigin.Trace.Move) := (decoded m).map fun p =>
  [false,true].flatMap fun i => [false,true].map fun j => (p.cells i j).map List.length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem three_tables : (First.moves stopped.net).map counts =
    [some [some 1,some 0,some 0,some 1],some [some 2,some 0,some 0,some 4],some [some 1,some 0,some 0,some 2]] := by
  decide +kernel

def continuation := CopyScopeReplay.run (SourceSocketPins.answer term tests) 30 stopped

theorem continued : Trace (Fires reader term) (CopyScopeReplay.frames term (place true) 12 ++ continuation.1)
    (refInit (place true) term) continuation.2 :=
  (SourceTableSemantics.mono_trace (fun h => SourceSocketPins.of_scope h) (CopyScopeReplay.native term (place true) 12)).append
    (CopyScopeReplay.trace (fun h => SourceSocketPins.justified h) _ _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem continued_shape : continuation.1.map Frame.action = List.replicate 3 (actionOf .dupPos .dupNeg true) ∧
    (First.moves continuation.2.net).length = 2 := by decide +kernel

private abbrev frames := CopyScopeReplay.frames term (place true) 12 ++ continuation.1

private def appears (m : PortOrigin.Trace.Move) :=
  (ProducerBindingTransport.key stopped m.i m.j).any fun k =>
    (TraceSourceJoin.contacts [] frames).any fun c => c.answer &&
      ProducerBindingTransport.key c.state c.positive c.negative == some k &&
      decide (c.state.initialNet = stopped.initialNet)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem appear : (First.moves stopped.net).all appears = true := by decide +kernel

/-- From any competing source-admitted prefix, a single continuation
    suffices to exhibit all three contacts in the combined trace. -/
theorem other_prefix (other : Trace (Fires reader term) ys (refInit (place true) term) u) :
    ∃ gs v, Trace (Fires reader term) gs u v ∧ gs.length ≤ frames.length ∧
      ∀ m ∈ First.moves stopped.net, ∃ c ∈ TraceSourceJoin.contacts [] (ys ++ gs),
        ProducerBindingTransport.Same stopped m.i m.j c.state c.positive c.negative ∧
        c.answer = true ∧ ∃ p b, GraphWitness term p (script b) ∧
          reader term c.state c.positive c.negative (script b) p.cells ∧
          ∀ xs out, reader term c.state c.positive c.negative xs out → out = p.cells := by
  obtain ⟨gs,v,run_,len,match_⟩ := SourceReportSchedules.match_contacts
    (s := refInit (place true) term) (xs := frames) (r := continuation.2) (t := term)
    SourceSocketPins.consistent (compileRoot_wellFormed _ _ ThreeCallsIncidence.closed) continued other
  refine ⟨gs,v,run_,len,fun m mem => ?_⟩
  obtain ⟨k,p,b,name,_,graph,read,_,atKey⟩ := at_each m mem
  have seen := List.all_eq_true.mp appear m mem
  simp only [appears,name,Option.any_some,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at seen
  obtain ⟨c,here,⟨ann,id_⟩,base⟩ := seen
  obtain ⟨a,there,⟨k',cName,aName⟩,ans,tables⟩ := match_ c here
  cases Option.some.inj (cName.symm.trans id_)
  have src := atKey _ _ _ (of_decide_eq_true base) id_
  have self := atKey _ _ _ rfl name
  refine ⟨a,there,⟨_,name,aName⟩,ans.trans ann,p,b,graph,?_⟩
  change reader term a.state a.positive a.negative = reader term c.state c.positive c.negative at tables
  rw [tables]
  exact ⟨(src _ _).mpr ((self _ _).mp read),fun _ _ hit => CopyScopeHistory.value ((src _ _).mp hit)⟩

end S8S10.PortOrigin.ThreeCallsPortWitness
