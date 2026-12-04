import S8S10.FrontCopyDivergence
import S8S10.OmegaPrefixReplay

namespace S8S10.PortOrigin.FrontCopyOmegaLoop

open GroupedRequestOrigins (Request History Label decision)
open GroupedRequestMachine (Record Node init decorate)
open FrontCopyMachine (machine implementation)
open ReferenceExamples (omega)
open Schedule (Trace Steps)

private def use (branch : Bool) : Source.Addr := [.arg,.body,if branch then .arg else .fn]
private def request (owner : History) : Request := ⟨owner,use true,⟨[use false],[use true]⟩⟩

/-- At the checkpoint one application has already been forced. Its two forks
    have the same lexical cut and different dynamic owners. -/
structure Owners where
  left : History
  right : History
  leftApp : History
  rightApp : History

def Owners.next (s : Owners) : Owners :=
  let copying := request s.left
  ⟨copying.through false s.right,copying.through true s.right,
   copying.through false s.rightApp,copying.through true s.rightApp⟩

theorem next_distinct (s : Owners) : s.next.left ≠ s.next.right := by
  intro eq
  have paths := (History.copy.inj eq).2.1
  exact (by decide : use false ≠ use true) (List.cons.inj paths).1

private def pp (i a j b : Nat) : Wire := (.port i a,.port j b)

def net (s : Owners) : Net Node :=
  ⟨[(13,.core .lam (some (.syntax s.right))),(17,.core .lapp (some (.syntax s.rightApp))),
    (20,.core .app (some (.syntax s.leftApp))),(21,.core .nfrcNeg none),
    (22,.core .dupNeg (some (.fork (request s.left)))),(23,.core .dupNeg (some (.fork (request s.right))))],
   [pp 23 1 17 2,pp 22 1 20 0,pp 23 2 17 1,pp 22 2 20 1,pp 13 1 23 0,
    pp 13 0 22 0,(.pin 0,.port 21 1),pp 13 2 17 0,pp 21 0 20 2]⟩

/-- Node identifiers refer to the representative at the start of one period.
    The three entries at the end are the crossing and both newborn operands. -/
def moves : List (Nat × Nat) := [(13,22),(24,20),(17,27),(28,21),(26,23),(37,30),(36,31)]

private def recordAt (g : Net Node) (i : Nat) : Record := do
  let .core _ r ← g.nodes.lookup i | none
  return ← r

private def rhs (a b : Tag) (d : Bool) := (nativeRhs d a b).getD default

private def out (g : Net Node) (i j : Nat) (a b : Tag) (d : Bool) : Net Node :=
  let p := recordAt g i
  let n := recordAt g j
  let r := rhs a b d
  contract (cellSignature Record Empty) g i j (.core a p) (.core b n)
    (decorate r (fun slot _ => FrontCopyMachine.newborn a b p n r slot))

private def charge (a b : Tag) (d : Bool) : Charge := ⟨some (actionOf a b d),0⟩

def charges : List Charge := [charge .lam .dupNeg false,charge .lam .app false,charge .lapp .dupNeg false,
  charge .lapp .nfrcNeg false,charge .dupPos .dupNeg false,charge .dupPos .dupNeg true,charge .dupPos .dupNeg true]

private def site (g : Net Node) (i j : Nat) := (GroupedThreeUseRuns.sites g).find? fun s => s.i == i && s.j == j

private theorem step (g : Net Node) (i j : Nat) (a b : Tag) (d : Bool)
    (active : site g i j = some ⟨i,j,.core a (recordAt g i),.core b (recordAt g j)⟩)
    (choice : decision a b (recordAt g i) (recordAt g j) = some d)
    (rule : nativeRhs d a b = some (rhs a b d))
    (cost : managerCount (decorate (rhs a b d)
      (fun slot _ => FrontCopyMachine.newborn a b (recordAt g i) (recordAt g j) (rhs a b d) slot)) = 0) :
    FrontCopyMachine.fireAt g i j = some (charge a b d,out g i j a b d) := by
  unfold FrontCopyMachine.fireAt
  rw [show (GroupedThreeUseRuns.sites g).find? _ = _ from active]
  simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,FrontCopyMachine.rule,choice,rule]
  rw [cost]
  rfl

private def stored (before : Net Node) (i j : Nat) (a b : Tag) (d : Bool) (base : Nat) (g : Net Tag) :=
  decorate g fun n _ => if n < base then recordAt before n else
    FrontCopyMachine.newborn a b (recordAt before i) (recordAt before j) (rhs a b d) (n-base)

private def phase1 (s : Owners) := stored (net s) 13 22 .lam .dupNeg false 24
  ⟨[(17,.lapp),(20,.app),(21,.nfrcNeg),(23,.dupNeg),(24,.lam),
      (25,.lam),(26,.dupPos),(27,.dupNeg)],
   [pp 20 1 25 0,pp 20 0 24 0,pp 17 0 27 0,pp 23 0 26 0,pp 23 1 17 2,
      pp 23 2 17 1,(.pin 0,.port 21 1),pp 21 0 20 2,pp 24 1 26 1,pp 24 2 27 1,
      pp 25 1 26 2,pp 25 2 27 2]⟩
private theorem out1 (s : Owners) : out (net s) 13 22 .lam .dupNeg false = phase1 s := by rfl

private def phase2 (s : Owners) := stored (phase1 s) 24 20 .lam .app false 28
  ⟨[(17,.lapp),(21,.nfrcNeg),(23,.dupNeg),(25,.lam),(26,.dupPos),
      (27,.dupNeg)],
   [pp 27 1 21 0,pp 26 1 25 0,pp 17 0 27 0,pp 23 0 26 0,pp 23 1 17 2,
      pp 23 2 17 1,(.pin 0,.port 21 1),pp 25 1 26 2,pp 25 2 27 2]⟩
private theorem out2 (s : Owners) : out (phase1 s) 24 20 .lam .app false = phase2 s := by rfl

private def phase3 (s : Owners) := stored (phase2 s) 17 27 .lapp .dupNeg false 28
  ⟨[(21,.nfrcNeg),(23,.dupNeg),(25,.lam),(26,.dupPos),(28,.lapp),
      (29,.lapp),(30,.dupNeg),(31,.dupNeg)],
   [pp 25 2 29 0,pp 21 0 28 0,pp 23 1 31 0,pp 23 2 30 0,pp 26 1 25 0,
      pp 23 0 26 0,(.pin 0,.port 21 1),pp 25 1 26 2,pp 28 1 30 1,pp 28 2 31 1,
      pp 29 1 30 2,pp 29 2 31 2]⟩
private theorem out3 (s : Owners) : out (phase2 s) 17 27 .lapp .dupNeg false = phase3 s := by rfl

private def phase4 (s : Owners) := stored (phase3 s) 28 21 .lapp .nfrcNeg false 32
  ⟨[(23,.dupNeg),(25,.lam),(26,.dupPos),(29,.lapp),(30,.dupNeg),
      (31,.dupNeg),(32,.app),(33,.nfrcNeg)],
   [(.pin 0,.port 33 1),pp 31 1 32 0,pp 30 1 32 1,pp 25 2 29 0,pp 23 1 31 0,
      pp 23 2 30 0,pp 26 1 25 0,pp 23 0 26 0,pp 25 1 26 2,pp 29 1 30 2,
      pp 29 2 31 2,pp 33 0 32 2]⟩
private theorem out4 (s : Owners) : out (phase3 s) 28 21 .lapp .nfrcNeg false = phase4 s := by rfl

private def phase5 (s : Owners) := stored (phase4 s) 26 23 .dupPos .dupNeg false 34
  ⟨[(25,.lam),(29,.lapp),(30,.dupNeg),(31,.dupNeg),(32,.app),
      (33,.nfrcNeg),(34,.dupNeg),(35,.dupNeg),(36,.dupPos),(37,.dupPos)],
   [pp 30 0 37 0,pp 31 0 36 0,pp 25 1 35 0,pp 25 0 34 0,(.pin 0,.port 33 1),
      pp 31 1 32 0,pp 30 1 32 1,pp 25 2 29 0,pp 29 1 30 2,pp 29 2 31 2,
      pp 33 0 32 2,pp 34 1 36 1,pp 34 2 37 1,pp 35 1 36 2,pp 35 2 37 2]⟩
private theorem out5 (s : Owners) : out (phase4 s) 26 23 .dupPos .dupNeg false = phase5 s := by rfl

private def phase6 (s : Owners) := stored (phase5 s) 37 30 .dupPos .dupNeg true 38
  ⟨[(25,.lam),(29,.lapp),(31,.dupNeg),(32,.app),(33,.nfrcNeg),
      (34,.dupNeg),(35,.dupNeg),(36,.dupPos)],
   [pp 35 2 29 1,pp 34 2 32 1,pp 31 0 36 0,pp 25 1 35 0,pp 25 0 34 0,
      (.pin 0,.port 33 1),pp 31 1 32 0,pp 25 2 29 0,pp 29 2 31 2,pp 33 0 32 2,
      pp 34 1 36 1,pp 35 1 36 2]⟩
private theorem out6 (s : Owners) : out (phase5 s) 37 30 .dupPos .dupNeg true = phase6 s := by rfl

private def phase7 (s : Owners) := stored (phase6 s) 36 31 .dupPos .dupNeg true 37
  ⟨[(25,.lam),(29,.lapp),(32,.app),(33,.nfrcNeg),(34,.dupNeg),
      (35,.dupNeg)],
   [pp 35 1 29 2,pp 34 1 32 0,pp 35 2 29 1,pp 34 2 32 1,pp 25 1 35 0,
      pp 25 0 34 0,(.pin 0,.port 33 1),pp 25 2 29 0,pp 33 0 32 2]⟩
private theorem out7 (s : Owners) : out (phase6 s) 36 31 .dupPos .dupNeg true = phase7 s := by rfl

def move (i : Nat) := if 12 ≤ i ∧ i < 24 then i+12 else if 24 ≤ i ∧ i < 36 then i-12 else i

private theorem involution (i : Nat) : move (move i) = i := by
  unfold move
  repeat' split
  all_goals omega

private theorem returns (s : Owners) : phase7 s = (net s.next).renameNodes move := by rfl

def crossing (s : Owners) := phase4 s
def bothOperands (s : Owners) := phase5 s
def lastOperand (s : Owners) := phase6 s

/-- The crossing sees the previous fork at 23. Its positive is slot 2 of
    the lambda copy allocated at 24. The later ANN pairs pair COMM slots
    3,2 (base 34) with LAPP slots 2,3 (base 28), respectively. -/
theorem allocation_bases (s : Owners) :
    (net s).nextId = 24 ∧
    (FrontCopyMachine.replay (net s) [(13,22),(24,20)]).map (fun x => x.2.nextId) = some 28 ∧
    (crossing s).nextId = 34 := by
  have one := step (net s) 13 22 .lam .dupNeg false rfl rfl rfl rfl
  have two := step (phase1 s) 24 20 .lam .app false rfl rfl rfl rfl
  refine ⟨rfl,?_,rfl⟩
  simp only [FrontCopyMachine.replay,one,two,out1,out2,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

def FanFrames (s : Owners) : Prop :=
  FrontCopyMachine.replay (net s) (moves.take 4) = some (charges.take 4,crossing s) ∧
  FrontCopyMachine.fireAt (crossing s) 26 23 = some (charge .dupPos .dupNeg false,bothOperands s) ∧
  FrontCopyMachine.fireAt (bothOperands s) 37 30 = some (charge .dupPos .dupNeg true,lastOperand s) ∧
  FrontCopyMachine.fireAt (lastOperand s) 36 31 = some (charge .dupPos .dupNeg true,(net s.next).renameNodes move)

set_option maxRecDepth 65536 in
private theorem checked_round (s : Owners) (apart : s.left ≠ s.right) :
    FrontCopyMachine.replay (net s) moves = some (charges,(net s.next).renameNodes move) ∧ FanFrames s := by
  have one := step (net s) 13 22 .lam .dupNeg false rfl rfl rfl rfl
  have two := step (phase1 s) 24 20 .lam .app false rfl rfl rfl rfl
  have three := step (phase2 s) 17 27 .lapp .dupNeg false rfl rfl rfl rfl
  have four := step (phase3 s) 28 21 .lapp .nfrcNeg false rfl rfl rfl rfl
  have five := step (phase4 s) 26 23 .dupPos .dupNeg false rfl
    (by change some ((s.left == s.right) && (use true == use true)) = some false; simp [apart]) rfl rfl
  have six := step (phase5 s) 37 30 .dupPos .dupNeg true rfl
    (by change some ((s.left == s.left) && (use true == use true)) = some true; simp) rfl rfl
  have seven := step (phase6 s) 36 31 .dupPos .dupNeg true rfl
    (by change some ((s.left == s.left) && (use true == use true)) = some true; simp) rfl rfl
  constructor
  · rw [← returns]
    simp only [moves,FrontCopyMachine.replay,one,two,three,four,five,six,seven,out1,out2,out3,out4,out5,out6,out7,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rfl
  · unfold FanFrames crossing bothOperands lastOperand
    refine ⟨?_,by simpa only [out5] using five,by simpa only [out6] using six,
      by simpa only [out7,returns] using seven⟩
    change FrontCopyMachine.replay (net s) [(13,22),(24,20),(17,27),(28,21)] = _
    simp only [FrontCopyMachine.replay,one,two,three,four,out1,out2,out3,out4,Option.bind_eq_bind,
      Option.bind_some,Option.pure_def]
    rfl

theorem round_replay (s : Owners) (apart : s.left ≠ s.right) :
    FrontCopyMachine.replay (net s) moves = some (charges,(net s.next).renameNodes move) :=
  (checked_round s apart).1

theorem fan_frames (s : Owners) (apart : s.left ≠ s.right) : FanFrames s :=
  (checked_round s apart).2

theorem cycle (s : Owners) (apart : s.left ≠ s.right) :
    Trace (Fire machine) charges (graphOf (net s)) (graphOf (net s.next)) := by
  have path := (FrontCopyMachine.replay_trace (round_replay s apart)).1
  rwa [← graphOf_rename _ move move involution involution] at path

private def input := init allLAPP omega
private def prefixRun := FrontCopyControls.follow 10 input
private theorem ready : prefixRun.isSome := by decide +kernel
private def initialPrefix := prefixRun.get ready

private def initialOwner (id : Nat) : History :=
  match recordAt initialPrefix.2 id with
  | some (.syntax h) => h
  | some (.fork q) => q.owner
  | _ => .source []

def first : Owners := ⟨initialOwner 22,initialOwner 23,initialOwner 20,initialOwner 17⟩
private theorem seed : initialPrefix.2 = net first ∧ first.left ≠ first.right ∧ initialPrefix.1.length = 10 := by
  decide +kernel

def generation : Nat → Owners
  | 0 => first
  | k+1 => (generation k).next

theorem distinct (k : Nat) : (generation k).left ≠ (generation k).right := by
  cases k with
  | zero => exact seed.2.1
  | succ k => exact next_distinct _

/-- The compiled, all-LAPP physical net reaches the template in ten fires.
    Each subsequent seven-fire trace reaches the next template, retaining
    the new histories and the three actual fan charges. -/
theorem reaches (k : Nat) :
    ∃ cs, Trace (Fire machine) cs (graphOf (init allLAPP omega)) (graphOf (net (generation k))) ∧
      cs.length = 10 + 7*k := by
  induction k with
  | zero =>
    have path : Trace (Fire machine) initialPrefix.1 (graphOf input) (graphOf initialPrefix.2) :=
      FrontCopyControls.follow_sound (Option.some_get ready).symm
    rw [seed.1] at path
    exact ⟨_,path,seed.2.2⟩
  | succ k ih =>
    obtain ⟨cs,path,size⟩ := ih
    exact ⟨cs ++ charges,path.append (cycle _ (distinct k)),by simp [charges,size,Nat.mul_succ,Nat.add_assoc]⟩

private theorem closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Scoped,Term.Closed]
private abbrev initial := start implementation allLAPP omega closed

theorem physical_no_halt (pre : Steps (RunStep implementation) m initial h) :
    ¬ Schedule.Terminal (RunStep implementation) h := by
  apply Schedule.no_halt_of_unbounded (PhysicalSquare.live_diamond implementation) _ pre
  intro k
  obtain ⟨cs,path,size⟩ := reaches k
  obtain ⟨u,_,lift⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) path initial rfl
  exact ⟨cs.length,u,by omega,lift.steps⟩

theorem physical_all_diverge :
    Schedule.InfiniteRun (RunStep implementation) initial ∧
    ∀ {out}, Schedule.MaximalRun (RunStep implementation) initial out → out = none :=
  Schedule.divergent_maximal physical_no_halt

theorem reference_no_halt (pre : Steps (RefStep FrontCopyFanHistory.compareRequests) m (refInit allLAPP omega) r) :
    ¬ Schedule.Terminal (RefStep FrontCopyFanHistory.compareRequests) r := by
  intro stop
  let sim := FrontCopyFanRefinement.refinement
  obtain ⟨_,path,_⟩ := pre.labels
  obtain ⟨_,_,lift,_,rel⟩ := sim.replayTrace path (sim.initial _ _ closed)
  obtain ⟨_,_,finish,_,_,halt⟩ := sim.finish rel stop
  exact physical_no_halt (lift.append finish).steps halt

theorem reference_all_diverge :
    Schedule.InfiniteRun (RefStep FrontCopyFanHistory.compareRequests) (refInit allLAPP omega) ∧
    ∀ {out}, Schedule.MaximalRun (RefStep FrontCopyFanHistory.compareRequests) (refInit allLAPP omega) out → out = none :=
  Schedule.divergent_maximal reference_no_halt

end S8S10.PortOrigin.FrontCopyOmegaLoop
