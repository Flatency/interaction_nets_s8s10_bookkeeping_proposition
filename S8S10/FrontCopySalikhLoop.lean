import S8S10.FrontCopyControls

namespace S8S10.PortOrigin.FrontCopySalikhLoop

open GroupedRequestMachine (Record Node init decorate)
open GroupedRequestOrigins (Label Request History decision)
open GroupedThreeUseRuns (sites sites_spec)
open GroupedReferenceProjection (Site)
open FrontCopyMachine (machine)

set_option maxRecDepth 250000
set_option maxHeartbeats 6000000

private def side (b : Bool) : Source.Addr := [.arg,.body,.fn,.body,if b then .arg else .fn]
private def req (o : History) : Request := ⟨o,side true,⟨[side false],[side true]⟩⟩

structure Histories where
  lambda : History
  left : History
  right : History
  leftApp : History
  rightApp : History

private def pp (i s j t : Nat) : Wire := (.port i s,.port j t)

/-- Six live nodes. The only constraint on the five input histories is
    imposed by the COMM itself: the two negative fronts have distinct owners. -/
private def shape : Net Tag :=
  ⟨[(0,.nfrcNeg),(40,.lam),(43,.dupNeg),(44,.dupNeg),(47,.app),(48,.app)],
   [pp 44 2 48 1,pp 43 2 47 1,pp 48 2 40 2,pp 47 2 0 0,pp 44 1 48 0,pp 43 1 47 0,
    pp 40 1 44 0,pp 40 0 43 0,(.pin 0,.port 0 1)]⟩

private abbrev Book := Nat → Tag → Record

private def book (s : Histories) : Book
  | 40,_ => some (.syntax s.lambda)
  | 43,_ => some (.front (req s.left) none)
  | 44,_ => some (.front (req s.right) none)
  | 47,_ => some (.syntax s.leftApp)
  | 48,_ => some (.syntax s.rightApp)
  | _,_ => none

def net (s : Histories) := decorate shape (book s)

def Histories.next (s : Histories) : Histories :=
  let q := req s.left
  ⟨q.through true s.lambda,q.through false s.right,q.through true s.right,
    q.through false s.rightApp,q.through true s.rightApp⟩

theorem next_distinct (s : Histories) : s.next.left ≠ s.next.right := by
  intro eq
  have h := (History.copy.inj eq).2.1
  have : side false = side true := List.cons.inj h |>.1
  contradiction

private def move (i : Nat) := if 40 ≤ i ∧ i < 50 then i+10 else if 50 ≤ i ∧ i < 60 then i-10 else i
private theorem move_twice (i : Nat) : move (move i) = i := by
  unfold move
  repeat' split
  all_goals omega

private def rhs (d : Bool) (a b : Tag) := (nativeRhs d a b).getD default

private def born (old : Book) (i j : Nat) (a b : Tag) (d : Bool) : Book :=
  fun slot _ => FrontCopyMachine.newborn a b (old i a) (old j b) (rhs d a b) slot

private def update (old : Book) (i j : Nat) (a b : Tag) (d : Bool) (base : Nat) : Book :=
  fun n tag => if n < base then old n tag else born old i j a b d (n-base) tag

private theorem coloured_step {g h : Net Tag} (old : Book) {i j base : Nat} {a b : Tag} {d : Bool}
    (active : ActiveAt nativeSignature g i j a b)
    (choice : decision a b (old i a) (old j b) = some d)
    (rule : nativeRhs d a b = some (rhs d a b))
    (fresh : g.nextId = base) (geometry : contract nativeSignature g i j a b (rhs d a b) = h) :
    ∃ c, Fire machine (graphOf (decorate g old)) c (graphOf (decorate h (update old i j a b d base))) := by
  let patch : Patch Record Empty := ⟨decorate (rhs d a b) (born old i j a b d),some (actionOf a b d)⟩
  have selected : machine.rule (.core a (old i a)) (.core b (old j b)) = some patch := by
    change FrontCopyMachine.rule (.core a (old i a)) (.core b (old j b)) = some patch
    simp only [FrontCopyMachine.rule]
    exact Option.bind_eq_some_iff.mpr ⟨d,choice,Option.bind_eq_some_iff.mpr ⟨_,rule,rfl⟩⟩
  have live : ActiveAt (cellSignature Record Empty) (decorate g old) i j (.core a (old i a)) (.core b (old j b)) :=
    ⟨active.1,List.mem_map.mpr ⟨_,active.2.1,rfl⟩,List.mem_map.mpr ⟨_,active.2.2.1,rfl⟩,active.2.2.2⟩
  have ids : (decorate g old).nextId = g.nextId := by
    rw [← GroupedReferenceProjection.erase_next,GroupedRequestMachine.erase_decorate]
  have same : contract (cellSignature Record Empty) (decorate g old) i j (.core a (old i a)) (.core b (old j b))
      patch.rhs = decorate h (update old i j a b d base) := by
    rw [← geometry]
    unfold contract
    rw [ids]
    simp only [patch,decorate,Net.mk.injEq,List.map_append,List.map_map,List.filter_map]
    refine ⟨?_,rfl⟩
    congr 1
    · apply List.map_congr_left
      rintro ⟨n,t⟩ hn
      have lt : n < base := fresh ▸ Net.lt_nextId_of_mem (List.mem_filter.mp hn).1
      change (_,Cell.core t (old n t)) = (_,Cell.core t (update old i j a b d base n t))
      simp [update,lt]
    · apply List.map_congr_left
      rintro ⟨n,t⟩ _
      change (_,Cell.core t (born old i j a b d n t)) =
        (_,Cell.core t (update old i j a b d base (g.nextId+n) t))
      simp [update,fresh,show ¬ base+n < base by omega]
  exact ⟨_,same ▸ Fire.fire live selected⟩

private instance (g : Net Tag) (i j : Nat) (a b : Tag) : Decidable (ActiveAt nativeSignature g i j a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

private def shape1 : Net Tag :=
  ⟨[(0,.nfrcNeg),(44,.dupNeg),(47,.app),(48,.app),(49,.lam),(50,.lam),(51,.dupPos),(52,.dupNeg)],
   [pp 47 1 50 0,pp 47 0 49 0,pp 48 2 52 0,pp 44 0 51 0,pp 44 2 48 1,pp 47 2 0 0,pp 44 1 48 0,
    (.pin 0,.port 0 1),pp 49 1 51 1,pp 49 2 52 1,pp 50 1 51 2,pp 50 2 52 2]⟩
private def book1 (s : Histories) := update (book s) 40 43 .lam .dupNeg false 49

private def shape2 : Net Tag :=
  ⟨[(0,.nfrcNeg),(44,.dupNeg),(48,.app),(50,.lam),(51,.dupPos),(52,.dupNeg)],
   [pp 52 1 0 0,pp 51 1 50 0,pp 48 2 52 0,pp 44 0 51 0,pp 44 2 48 1,pp 44 1 48 0,(.pin 0,.port 0 1),
    pp 50 1 51 2,pp 50 2 52 2]⟩
private def book2 (s : Histories) := update (book1 s) 49 47 .lam .app false 53

private def shape3 : Net Tag :=
  ⟨[(0,.nfrcNeg),(48,.app),(50,.lam),(52,.dupNeg),(53,.dupNeg),(54,.dupNeg),(55,.dupPos),(56,.dupPos)],
   [pp 48 1 56 0,pp 48 0 55 0,pp 50 1 54 0,pp 50 0 53 0,pp 52 1 0 0,pp 48 2 52 0,(.pin 0,.port 0 1),
    pp 50 2 52 2,pp 53 1 55 1,pp 53 2 56 1,pp 54 1 55 2,pp 54 2 56 2]⟩
private def book3 (s : Histories) := update (book2 s) 51 44 .dupPos .dupNeg false 53

private def shape4 : Net Tag :=
  ⟨[(0,.nfrcNeg),(50,.lam),(52,.dupNeg),(53,.dupNeg),(54,.dupNeg),(56,.dupPos),(57,.app),(58,.app),
    (59,.dupNeg),(60,.dupPos)],
   [pp 52 0 60 0,pp 56 0 59 0,pp 54 1 58 0,pp 53 1 57 0,pp 50 1 54 0,pp 50 0 53 0,pp 52 1 0 0,
    (.pin 0,.port 0 1),pp 50 2 52 2,pp 53 2 56 1,pp 54 2 56 2,pp 57 1 59 1,pp 57 2 60 1,pp 58 1 59 2,
    pp 58 2 60 2]⟩
private def book4 (s : Histories) := update (book3 s) 55 48 .dupPos .app false 57

private def shape5 : Net Tag :=
  ⟨[(0,.nfrcNeg),(50,.lam),(53,.dupNeg),(54,.dupNeg),(56,.dupPos),(57,.app),(58,.app),(59,.dupNeg)],
   [pp 58 2 50 2,pp 57 2 0 0,pp 56 0 59 0,pp 54 1 58 0,pp 53 1 57 0,pp 50 1 54 0,pp 50 0 53 0,
    (.pin 0,.port 0 1),pp 53 2 56 1,pp 54 2 56 2,pp 57 1 59 1,pp 58 1 59 2]⟩
private def book5 (s : Histories) := update (book4 s) 60 52 .dupPos .dupNeg true 61

private def shape6 : Net Tag :=
  ⟨[(0,.nfrcNeg),(50,.lam),(53,.dupNeg),(54,.dupNeg),(57,.app),(58,.app)],
   [pp 54 2 58 1,pp 53 2 57 1,pp 58 2 50 2,pp 57 2 0 0,pp 54 1 58 0,pp 53 1 57 0,pp 50 1 54 0,
    pp 50 0 53 0,(.pin 0,.port 0 1)]⟩
private def book6 (s : Histories) := update (book5 s) 56 59 .dupPos .dupNeg true 60

private theorem returns (s : Histories) : decorate shape6 (book6 s) = (net s.next).renameNodes move := rfl

theorem cycle (s : Histories) (apart : s.left ≠ s.right) :
    ∃ cs, Schedule.Trace (Fire machine) cs (graphOf (net s)) (graphOf (net s.next)) ∧ cs.length = 6 := by
  obtain ⟨c1,f1⟩ := coloured_step (g := shape) (h := shape1) (book s)
    (i := 40) (j := 43) (base := 49) (a := .lam) (b := .dupNeg) (d := false)
    (by decide +kernel) (rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c2,f2⟩ := coloured_step (g := shape1) (h := shape2) (book1 s)
    (i := 49) (j := 47) (base := 53) (a := .lam) (b := .app) (d := false)
    (by decide +kernel) (rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c3,f3⟩ := coloured_step (g := shape2) (h := shape3) (book2 s)
    (i := 51) (j := 44) (base := 53) (a := .dupPos) (b := .dupNeg) (d := false)
    (by decide +kernel) (by change some (s.left == s.right && side true == side true) = some false; simp [apart]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c4,f4⟩ := coloured_step (g := shape3) (h := shape4) (book3 s)
    (i := 55) (j := 48) (base := 57) (a := .dupPos) (b := .app) (d := false)
    (by decide +kernel) (rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c5,f5⟩ := coloured_step (g := shape4) (h := shape5) (book4 s)
    (i := 60) (j := 52) (base := 61) (a := .dupPos) (b := .dupNeg) (d := true)
    (by decide +kernel) (by change some (s.left == s.left && side true == side true) = some true; simp) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c6,f6⟩ := coloured_step (g := shape5) (h := shape6) (book5 s)
    (i := 56) (j := 59) (base := 60) (a := .dupPos) (b := .dupNeg) (d := true)
    (by decide +kernel) (by change some (s.left == s.left && side true == side true) = some true; simp) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change Fire machine _ _ (graphOf (decorate shape6 (book6 s))) at f6
  rw [returns,← graphOf_rename _ move move move_twice move_twice] at f6
  exact ⟨[c1,c2,c3,c4,c5,c6],.cons f1 (.cons f2 (.cons f3 (.cons f4 (.cons f5 (.cons f6 .nil))))),rfl⟩

private def input := init (fun _ => true) SalikhmetovSource.source
private def initRun := FrontCopyControls.follow 25 input
private theorem init_ok : initRun.isSome := by decide +kernel
private def checkpoint := (initRun.get init_ok).2
private def startCharges := (initRun.get init_ok).1

private def historyOf (id : Nat) : History :=
  match checkpoint.nodes.lookup id with
  | some (.core _ (some (.syntax h))) => h
  | some (.core _ (some (.front q _))) => q.owner
  | _ => .source []

private def initial := Histories.mk (historyOf 40) (historyOf 43) (historyOf 44) (historyOf 47) (historyOf 48)
private theorem seed : checkpoint = net initial ∧ initial.left ≠ initial.right ∧ startCharges.length = 25 := by
  decide +kernel

private theorem repeat_cycle (s : Histories) (apart : s.left ≠ s.right) (k : Nat) :
    ∃ cs g, Schedule.Trace (Fire machine) cs (graphOf (net s)) g ∧ cs.length = 6*k := by
  induction k generalizing s with
  | zero => exact ⟨[],_,.nil,rfl⟩
  | succ k ih =>
    obtain ⟨one,head,size⟩ := cycle s apart
    obtain ⟨rest,g,tail,count⟩ := ih s.next (next_distinct s)
    exact ⟨one ++ rest,g,head.append tail,by simp [size,count,Nat.mul_succ,Nat.add_comm]⟩

/-- The reachable six-node template can be traversed arbitrarily often.
    The charges come from actual rules on the full, changing histories. -/
theorem arbitrarily_long (k : Nat) :
    ∃ cs g, Schedule.Trace (Fire machine) cs
      (graphOf (init (fun _ => true) SalikhmetovSource.source)) g ∧ cs.length = 25+6*k := by
  have path : Schedule.Trace (Fire machine) startCharges (graphOf input) (graphOf checkpoint) :=
    FrontCopyControls.follow_sound (Option.some_get init_ok).symm
  rw [seed.1] at path
  obtain ⟨rest,g,tail,count⟩ := repeat_cycle initial seed.2.1 k
  exact ⟨_,g,path.append tail,by rw [List.length_append,seed.2.2,count]⟩

end S8S10.PortOrigin.FrontCopySalikhLoop
