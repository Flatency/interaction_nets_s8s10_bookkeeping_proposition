import S8S10.FamilyWitnessReference
import S8S10.SingletonFamilyScript
import S8S10.ThreeCallsPortWitness

namespace S8S10.PortOrigin.ThreeCallsFamilyReference

open ThreeCallsIncidence (term place identity closed)
open Source (Addr)
open Schedule (Trace Unlabelled MaximalRun)
open SourceTableSemantics (Fires)
open RepresentativePortReplay (GraphWitness FamilyScript)
open FamilyWitnessReference (answer)
open CopiedSocketSources (pins)

abbrev reader := FamilyWitnessReference.reader pins

private abbrev inner : Addr := [.arg,.arg]
private abbrev mid : Addr := [.arg]
def tests : List SourceSocketPins.Test := [([],[]),([[]],inner),([[],inner],mid),([[],inner,mid],[])]

private theorem scripts : ∀ x ∈ tests, FamilyScript term (x.1 ++ [x.2]) := by
  have checked : tests.all (fun x => SingletonFamilyScript.verify term (FiniteSourceHistory.initial term) [] (x.1 ++ [x.2])) := by
    decide +kernel
  exact fun x h => SingletonFamilyScript.sound (List.all_eq_true.mp checked x h)

def result := CopyScopeReplay.run (answer pins term tests) 30 (refInit (place true) term)

theorem path : Trace (Fires reader term) result.1 (refInit (place true) term) result.2 :=
  CopyScopeReplay.trace (fun h => FamilyWitnessReference.justified closed scripts h) _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem end_state : result.1.length = 25 ∧ ReferenceCertificate.stopped result.2.net = true ∧
    Readback.graphRoot? (graphOf result.2.net) = some identity := by decide +kernel

private def counts (m : PortOrigin.Trace.Move) := do
  let r := ThreeCallsPortWitness.continuation.2
  let k ← ProducerBindingTransport.key r m.i m.j
  let p ← pins term r.initialNet k
  return [false,true].flatMap fun i => [false,true].map fun j => (p.cells i j).map List.length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem after_fifteen : (First.moves ThreeCallsPortWitness.continuation.2.net).map counts =
    [some [some 1,some 0,some 0,some 1],some [some 2,some 0,some 0,some 2]] := by decide +kernel

private def objectDepth (c : SourceHistoryJoin.Contact) := do
  let k ← ProducerBindingTransport.key c.state c.positive c.negative
  let p ← pins term c.state.initialNet k
  return (c.answer,p.argBinder.copies.length)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem contacts : (TraceSourceJoin.contacts [] result.1).map objectDepth =
    [(false,0),(true,0),(true,0),(false,0),(true,0),(true,0),(true,0),(true,2),(true,4)].map some := by
  decide +kernel

/-- This source relation, including its graph evidence requirement, covers
    every waiting fan on every native prefix it admits on this input. Every
    other exposure of the named site has the same port interpretation. -/
theorem waiting (pre : Trace (Fires reader term) ys (refInit (place true) term) u) (live : HistoryOracle.LiveFan u i j) :
    ∃ k p xs d, ProducerBindingTransport.key u i j = some k ∧ pins term u.initialNet k = some p ∧
      GraphWitness term p xs ∧ BindingChoice.select p.cells = some d ∧ (∃ ps, reader term u i j ps p.cells) ∧
      ∀ v a b, v.initialNet = u.initialNet → ProducerBindingTransport.key v a b = some k →
        ∀ ps rows, reader term v a b ps rows ↔ CopyScopeHistory.developed p term ps rows :=
  FamilyWitnessReference.site_of_terminal closed path
    ((ReferenceCertificate.stopped_iff (fun _ _ _ => false) _).mp end_state.2.1) pre live

theorem maximal (run : MaximalRun (Unlabelled (Fires reader term)) (refInit (place true) term) out) :
    ∃ u, out = some (25,u) ∧ graphOf u.net = graphOf result.2.net ∧ Readback.graphRoot? (graphOf u.net) = some identity ∧
      ∀ v, Readback.graphRoot? (graphOf u.net) = some v ↔ LampingProjection.LampingResult term v := by
  obtain ⟨u,done_,_,bare⟩ := (FamilyWitnessReference.terminal_input closed path
    ((ReferenceCertificate.stopped_iff (fun _ _ _ => false) _).mp end_state.2.1)).2 run
  refine ⟨u,end_state.1 ▸ done_,bare,bare ▸ end_state.2.2,fun v => ?_⟩
  rw [bare,end_state.2.2,Option.some.injEq,LampingProjection.lampingResult_iff closed]
  exact ⟨fun h => h ▸ ThreeCallsIncidence.normal,ThreeCallsIncidence.normal.unique⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Multiplicities and the identity of the two producers are preserved
    together. The order displayed by the witness is only one allowed order. -/
theorem completed_contacts (tr : Trace (Fires reader term) xs (refInit (place true) term) r)
    (halt : Schedule.Terminal (Unlabelled (Fires reader term)) r) :
    ((TraceSourceJoin.contacts [] xs).map FamilyWitnessReference.siteLabel).Perm
      ((TraceSourceJoin.contacts [] result.1).map FamilyWitnessReference.siteLabel) ∧
    ((TraceSourceJoin.contacts [] xs).map SourceHistoryJoin.Contact.answer).Perm
      [false,true,true,false,true,true,true,true,true] := by
  have stop : Schedule.Terminal (Unlabelled (Fires reader term)) result.2 := by
    rintro u ⟨_,⟨⟨_,edge⟩,_⟩⟩
    exact (ReferenceCertificate.stopped_iff _ _).mp end_state.2.1 u ⟨_,edge⟩
  have perm := FamilyWitnessReference.same_contacts (s := refInit (place true) term)
    (compileRoot_wellFormed _ _ closed) tr path halt stop
  refine ⟨perm,?_⟩
  have bits := perm.map Prod.snd
  change ((TraceSourceJoin.contacts [] xs).map FamilyWitnessReference.siteLabel |>.map Prod.snd).Perm
    ((TraceSourceJoin.contacts [] result.1).map FamilyWitnessReference.siteLabel |>.map Prod.snd) at bits
  simp only [List.map_map] at bits
  change ((TraceSourceJoin.contacts [] xs).map SourceHistoryJoin.Contact.answer).Perm
    ((TraceSourceJoin.contacts [] result.1).map SourceHistoryJoin.Contact.answer) at bits
  exact bits.trans (List.Perm.of_eq (by decide +kernel))

def frozen := CopyScopeReplay.run (answer pins term tests) 80 (refInit allLAPP term)

theorem frozen_path : Trace (Fires reader term) frozen.1 (refInit allLAPP term) frozen.2 :=
  CopyScopeReplay.trace (fun h => FamilyWitnessReference.justified closed scripts h) _ _

private def unavailable (m : PortOrigin.Trace.Move) : Bool :=
  m.a == .dupPos && m.b == .dupNeg &&
    (ProducerBindingTransport.key frozen.2 m.i m.j).any (fun k => (pins term frozen.2.initialNet k).isNone)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem frozen_check : frozen.1.length = 25 ∧ (First.moves frozen.2.net).length = 3 ∧
    (First.moves frozen.2.net).all unavailable = true := by decide +kernel

/-- Failure is at port interpretation, before searching for any source
    script. A genuinely live frozen net is not a terminal witness. -/
theorem frozen_gap : frozen.1.length = 25 ∧ (First.moves frozen.2.net).length = 3 ∧
    ∀ m ∈ First.moves frozen.2.net, HistoryOracle.LiveFan frozen.2 m.i m.j ∧
      ∀ ps rows, ¬ reader term frozen.2 m.i m.j ps rows := by
  refine ⟨frozen_check.1,frozen_check.2.1,fun m mem => ?_⟩
  have test := List.all_eq_true.mp frozen_check.2.2 m mem
  simp only [unavailable,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨a,b⟩,missing⟩ := test
  have active := (First.mem_moves ..).mp mem
  rw [a,b] at active
  refine ⟨active,?_⟩
  rintro ps rows ⟨k,name,p,found,_⟩
  simp [name,found] at missing

theorem not_uniform (o : Oracle) :
    ¬ ReachableSourceReference.Represents reader ReachableSourceReference.closedInputs o := by
  intro rep
  have ne : First.moves frozen.2.net ≠ [] := fun eq => by simpa [eq] using frozen_gap.2.1
  let m := (First.moves frozen.2.net).head ne
  obtain ⟨live,missing⟩ := frozen_gap.2.2 m (List.head_mem ne)
  let site : SourceDecisionView.Site reader ReachableSourceReference.closedInputs :=
    ⟨allLAPP,term,closed,_,frozen.2,m.i,m.j,frozen_path,live⟩
  obtain ⟨ps,rows,read,_⟩ := (ReachableSourceReference.represents_iff.mp rep site _).mpr rfl
  exact missing ps rows read

end S8S10.PortOrigin.ThreeCallsFamilyReference
