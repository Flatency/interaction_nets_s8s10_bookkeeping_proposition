import S8S10.CompleteFamilyScript
import S8S10.FamilyWitnessErasure
import S8S10.FrozenSocketOrigins
import S8S10.ThreeCallsFamilyReference

namespace S8S10.PortOrigin.ThreeCallsFrozenFamilies

open ThreeCallsIncidence (term closed identity)
open Source (Addr)
open RepresentativePortReplay (FamilyScript GraphWitness)
open FrozenSocketOrigins (pins)
open FamilyWitnessReference (answer)
open Schedule (Trace Terminal Unlabelled MaximalRun)
open SourceTableSemantics (Fires)

abbrev reader := FamilyWitnessReference.reader pins
abbrev Test := SourceSocketPins.Test
def two : List Addr := [[.fn],[.arg]]
def four : List Addr := [[.fn,.fn],[.fn,.arg],[.arg,.fn],[.arg,.arg]]

/-- Each physical port can need a different member to be the last beta
    in its observation. Retain the other members of that family. -/
def variants (prior : List (List Addr)) (members : List Addr) :=
  members.map fun last => prior ++ [members.erase last ++ [last]]

def plans : List (List (List Addr)) :=
  let early := ThreeCallsFamilyReference.tests.map fun (pre,cut) => (pre ++ [cut]).map ([·])
  let roots : List (List Addr) := [[[]],[[]]]
  early ++ [roots] ++ variants roots two ++ variants (roots ++ [two]) four

def test? (rounds : List (List Addr)) : Option Test := do
  let cuts := rounds.flatten
  return (cuts.dropLast,← cuts.getLast?)

def tests := plans.filterMap test?

private theorem plans_sound : ∀ rounds ∈ plans, FamilyScript term rounds.flatten := by
  have ok : plans.all (CompleteFamilyScript.verify (LampingProjection.encode term) (LampingProjection.encode term) []) = true := by
    decide +kernel
  exact fun rounds mem => CompleteFamilyScript.sound (List.all_eq_true.mp ok rounds mem)

theorem scripts : ∀ x ∈ tests, FamilyScript term (x.1 ++ [x.2]) := by
  intro x mem
  obtain ⟨rounds,has,pick⟩ := List.mem_filterMap.mp mem
  obtain ⟨last,end_,eq⟩ := Option.bind_eq_some_iff.mp pick
  cases eq
  have splits := List.dropLast_concat_getLast (List.ne_nil_of_mem (List.mem_of_getLast? end_))
  rw [List.getLast_of_getLast?_eq_some end_] at splits
  simpa only [splits] using plans_sound rounds has

def result (A : Placement) := CopyScopeReplay.run (answer pins term tests) 80 (refInit A term)

theorem path (A : Placement) : Trace (Fires reader term) (result A).1 (refInit A term) (result A).2 :=
  CopyScopeReplay.trace (fun h => FamilyWitnessReference.justified closed scripts h) _ _

def profile (A : Placement) :=
  let (fs,r) := result A
  (fs.length,ReferenceCertificate.stopped r.net,Readback.graphRoot? (graphOf r.net))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frozen_end : profile allLAPP = (80,true,some identity) := by decide +kernel


private theorem end_state : (result allLAPP).1.length = 80 ∧ ReferenceCertificate.stopped (result allLAPP).2.net = true ∧
    Readback.graphRoot? (graphOf (result allLAPP).2.net) = some identity := by
  exact Prod.mk.inj frozen_end |>.imp_right (fun h => Prod.mk.inj h)

private theorem stopped : Terminal (RefStep (fun _ _ _ => false)) (result allLAPP).2 :=
  (ReferenceCertificate.stopped_iff _ _).mp end_state.2.1

/-- Every exposed pair, on any admitted native prefix of the conservative
    translation, has a lexical report witnessed on a Lamping graph. -/
theorem waiting (pre : Trace (Fires reader term) ys (refInit allLAPP term) u) (live : HistoryOracle.LiveFan u i j) :
    ∃ k p xs d, ProducerBindingTransport.key u i j = some k ∧ pins term u.initialNet k = some p ∧
      GraphWitness term p xs ∧ BindingChoice.select p.cells = some d ∧ (∃ ps, reader term u i j ps p.cells) ∧
      ∀ v a b, v.initialNet = u.initialNet → ProducerBindingTransport.key v a b = some k →
        ∀ ps rows, reader term v a b ps rows ↔ CopyScopeHistory.developed p term ps rows :=
  FamilyWitnessReference.site_of_terminal closed (path allLAPP) stopped pre live

theorem maximal (run : MaximalRun (Unlabelled (Fires reader term)) (refInit allLAPP term) out) :
    ∃ u, out = some (80,u) ∧ graphOf u.net = graphOf (result allLAPP).2.net ∧
      Readback.graphRoot? (graphOf u.net) = some identity ∧
      ∀ v, Readback.graphRoot? (graphOf u.net) = some v ↔ LampingProjection.LampingResult term v := by
  obtain ⟨u,done_,_,bare⟩ := (FamilyWitnessReference.terminal_input closed (path allLAPP) stopped).2 run
  refine ⟨u,end_state.1 ▸ done_,bare,bare ▸ end_state.2.2,fun v => ?_⟩
  rw [bare,end_state.2.2,Option.some.injEq,LampingProjection.lampingResult_iff closed]
  exact ⟨fun h => h ▸ ThreeCallsIncidence.normal,ThreeCallsIncidence.normal.unique⟩

private def choices (fs : List Frame) :=
  (TraceSourceJoin.contacts [] fs).map SourceHistoryJoin.Contact.answer

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem counts : (choices (result allLAPP).1).count false = 6 ∧
    (choices (result allLAPP).1).count true = 19 := by decide +kernel

theorem completed_contacts (tr : Trace (Fires reader term) xs (refInit allLAPP term) r)
    (halt : Terminal (Unlabelled (Fires reader term)) r) :
    ((TraceSourceJoin.contacts [] xs).map FamilyWitnessReference.siteLabel).Perm
      ((TraceSourceJoin.contacts [] (result allLAPP).1).map FamilyWitnessReference.siteLabel) ∧
      (choices xs).count false = 6 ∧ (choices xs).count true = 19 := by
  have stop : Terminal (Unlabelled (Fires reader term)) (result allLAPP).2 := by
    rintro u ⟨_,⟨⟨_,edge⟩,_⟩⟩
    exact (ReferenceCertificate.stopped_iff _ _).mp end_state.2.1 u ⟨_,edge⟩
  have perm := FamilyWitnessReference.same_contacts (s := refInit allLAPP term)
    (compileRoot_wellFormed _ _ closed) tr (path allLAPP) halt stop
  have bits := perm.map Prod.snd
  simp only [List.map_map] at bits
  change (choices xs).Perm (choices (result allLAPP).1) at bits
  exact ⟨perm,(bits.count_eq false).trans counts.1,(bits.count_eq true).trans counts.2⟩



theorem original_prefix : Trace (Fires reader term) ThreeCallsFamilyReference.frozen.1
    (refInit allLAPP term) ThreeCallsFamilyReference.frozen.2 := by
  apply SourceTableSemantics.mono_trace (P := ThreeCallsFamilyReference.reader) _ ThreeCallsFamilyReference.frozen_path
  rintro t r i j xs rows ⟨k,name,p,found,rest⟩
  exact ⟨k,name,p,by simp [FrozenSocketOrigins.pins,found],rest⟩

private structure Exposure where
  binder : Addr
  copies : List Addr
  cells : List (Option Nat)
  sourceWindow : Bool
  selection : Option Bool
  deriving DecidableEq

private def atOriginal (m : PortOrigin.Trace.Move) : Option Exposure := do
  let r := ThreeCallsFamilyReference.frozen.2
  let k ← ProducerBindingTransport.key r m.i m.j
  let p ← pins term r.initialNet k
  let ns := [false,true].flatMap fun i => [false,true].map fun j => (p.cells i j).map List.length
  return ⟨p.argBinder.origin,p.argBinder.copies,ns,SourceSocketPins.check term p [[]] [],BindingChoice.select p.cells⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The actual waiting ports at the old 25-step boundary. A single legal
    source beta window witnesses the diagonal for I and all four bindings
    for each of the two dynamic copies of D. -/
theorem three_exposures : (First.moves ThreeCallsFamilyReference.frozen.2.net).map atOriginal =
    [some ⟨[.fn,.body,.arg,.arg,.arg],[],[1,0,0,1].map some,true,some true⟩,
     some ⟨[.arg],[[.fn,.body,.arg,.arg,.fn]],[1,1,1,1].map some,true,some false⟩,
     some ⟨[.arg],[[.fn,.body,.arg,.fn]],[1,1,1,1].map some,true,some false⟩] := by decide +kernel

/-- All members must be developed if this particular round is proposed
    as the graph witness. The shorter path is a perfectly legal source
    reduction. Neither check tests the source for a normal form. -/
theorem incomplete_round :
    let rounds : List (List Addr) := [[[]],[[]],[[.fn]]]
    (FiniteSourceHistory.run (FiniteSourceHistory.initial term) rounds.flatten).isSome = true ∧
    CompleteFamilyScript.verify (LampingProjection.encode term) (LampingProjection.encode term) [] rounds = false := by
  decide +kernel

/-- Arbitrary finite source-admitted schedules agree with graph-certified
    schedules even when the individual source exposures are not family
    developments. These are physical frames of the native reference. -/
theorem lexical_prefixes :
    Trace (Fires (FamilyWitnessErasure.source pins) term) fs (refInit allLAPP term) u ↔
    Trace (Fires reader term) fs (refInit allLAPP term) u :=
  SourceAllowedRuns.AgreesFrom.traces (FamilyWitnessErasure.agrees closed (path allLAPP) stopped) .nil

theorem lexical_maximal (run : MaximalRun (Unlabelled (Fires (FamilyWitnessErasure.source pins) term))
    (refInit allLAPP term) out) :
    ∃ u, out = some (80,u) ∧ graphOf u.net = graphOf (result allLAPP).2.net ∧
      Readback.graphRoot? (graphOf u.net) = some identity ∧
      ∀ v, Readback.graphRoot? (graphOf u.net) = some v ↔ LampingProjection.LampingResult term v :=
  maximal ((SourceAllowedRuns.AgreesFrom.maximal (FamilyWitnessErasure.agrees closed (path allLAPP) stopped)).mp run)

/-- With just the body x x of D marked eager, two native pairs have
    producer keys but this decoder supplies no pins. This is a limit
    of this decoder even if the source witness search is unbounded. -/
def eagerBody : Placement := AffinePlacements.place [[.arg,.body]]

private def missing (r : RefState) (m : PortOrigin.Trace.Move) : Bool :=
  m.a == .dupPos && m.b == .dupNeg &&
    (ProducerBindingTransport.key r m.i m.j).any (fun k => (pins term r.initialNet k).isNone)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mixed_check : (result eagerBody).1.length = 40 ∧
    (First.moves (result eagerBody).2.net).length = 2 ∧
    (First.moves (result eagerBody).2.net).all (missing (result eagerBody).2) = true := by decide +kernel

theorem mixed_gap : (result eagerBody).1.length = 40 ∧
    (First.moves (result eagerBody).2.net).length = 2 ∧
    ∀ m ∈ First.moves (result eagerBody).2.net, HistoryOracle.LiveFan (result eagerBody).2 m.i m.j ∧
      ∀ xs rows, ¬ FamilyWitnessErasure.source pins term (result eagerBody).2 m.i m.j xs rows := by
  refine ⟨mixed_check.1,mixed_check.2.1,fun m mem => ?_⟩
  have test := List.all_eq_true.mp mixed_check.2.2 m mem
  simp only [missing,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨a,b⟩,absent⟩ := test
  have active := (First.mem_moves ..).mp mem
  rw [a,b] at active
  refine ⟨active,?_⟩
  rintro xs rows ⟨k,name,p,found,_⟩
  simp [name,found] at absent

end S8S10.PortOrigin.ThreeCallsFrozenFamilies
