import S8S10.FrontCopyOmegaLoop
import S8S10.ProducerEventFamilyExamples
import S8S10.ProducerEventReflection

namespace S8S10.PortOrigin.ProducerOmegaPeriod

open GroupedRequestOrigins (History Request decision)
open ProducerHistoryMachine (Record Node machine decorate)
open ProducerEventDiamond (Edge)
open ProducerScheduleCoverage (Event events project name)
open FrontCopyOmegaLoop (Owners generation)
open OmegaDynamicSource (parents)
open OmegaAuditedOrigins (seed Shape Names)
open ReferenceExamples (omega)
open Schedule (Trace Steps)
open FrontCopyFanHistory (compareRequests)
open SourceTableSemantics (Fires)

private abbrev Book := Nat → Tag → Record
private abbrev reader := CompleteKeyReference.reader ProducerEventFamilies.reports
private def geometry (j : Nat) := (OmegaPrefixReplay.conservative (10+j)).net
private def req (s : History) : Request :=
  ⟨s,[.arg,.body,.arg],⟨[[.arg,.body,.fn]],[[.arg,.body,.arg]]⟩⟩

/-- The unforced application, copied lambda and both forks carry their actual
    producer trees. The forced application and demand include an unnamed root. -/
private def book (s : Owners) (k : Nat) : Book
  | 13,_ => (some (.syntax s.right),some (parents k).object)
  | 17,_ => (some (.syntax s.rightApp),some (OmegaFrozenHistory.application k))
  | 20,_ => (some (.syntax s.leftApp),none)
  | 22,_ => (some (.fork (req s.left)),some (parents k).request)
  | 23,_ => (some (.fork (req s.right)),some (parents k).inner)
  | _,_ => (none,none)

private def rhs (a b : Tag) (d : Bool) := (nativeRhs d a b).getD default
private def advance (old : Book) (base i j : Nat) (a b : Tag) (d : Bool) : Book :=
  fun id tag => if id < base then old id tag else
    ProducerHistoryMachine.newborn a b (old i a) (old j b) (rhs a b d) (actionOf a b d) (id-base)
private def event (old : Book) (i j : Nat) (a b : Tag) (d : Bool) : Event :=
  ⟨.core a (old i a),.core b (old j b),⟨some (actionOf a b d),0⟩⟩

private theorem allocated (g : Net Tag) (records : Book) : (decorate g records).nextId = g.nextId := by
  obtain ⟨ns,ws⟩ := g
  induction ns with
  | nil => rfl
  | cons head tail ih => exact congrArg (max (head.1+1)) ih

private theorem coloured (old : Book) {i j base : Nat} {a b : Tag} {d : Bool} {g h : Net Tag}
    (active : ActiveAt nativeSignature g i j a b) (baseEq : g.nextId = base)
    (choice : decision a b (old i a).1 (old j b).1 = some d)
    (rule : nativeRhs d a b = some (rhs a b d)) (geom : contract nativeSignature g i j a b (rhs a b d) = h) :
    Edge machine (graphOf (decorate g old)) (event old i j a b d)
      (graphOf (decorate h (advance old base i j a b d))) := by
  let born : Book := fun slot _ => ProducerHistoryMachine.newborn a b (old i a) (old j b) (rhs a b d) (actionOf a b d) slot
  let patch : Patch Record Empty := ⟨decorate (rhs a b d) born,some (actionOf a b d)⟩
  have chosen : machine.rule (.core a (old i a)) (.core b (old j b)) = some patch := by
    change ProducerHistoryMachine.rule (.core a (old i a)) (.core b (old j b)) = some patch
    simp [ProducerHistoryMachine.rule,choice,rule,patch,born]
  have live : ActiveAt (cellSignature Record Empty) (decorate g old) i j (.core a (old i a)) (.core b (old j b)) :=
    ⟨active.1,List.mem_map.mpr ⟨_,active.2.1,rfl⟩,List.mem_map.mpr ⟨_,active.2.2.1,rfl⟩,active.2.2.2⟩
  have same : contract (cellSignature Record Empty) (decorate g old) i j (.core a (old i a)) (.core b (old j b))
      patch.rhs = decorate h (advance old base i j a b d) := by
    rw [← geom]
    unfold contract
    rw [allocated]
    simp only [patch,decorate,Net.mk.injEq,List.map_append,List.map_map,List.filter_map]
    refine ⟨?_,rfl⟩
    congr 1
    · apply List.map_congr_left
      rintro ⟨n,t⟩ hn
      have lt : n < base := baseEq ▸ Net.lt_nextId_of_mem (List.mem_filter.mp hn).1
      simp [advance,lt]
    · apply List.map_congr_left
      rintro ⟨n,t⟩ _
      simp [advance,born,baseEq,show ¬ base+n < base by omega]
  rw [← same]
  simpa only [event,patch,noManagers] using (Edge.fire (B := machine) live chosen)

private instance (g : Net Tag) (i j : Nat) (a b : Tag) : Decidable (ActiveAt nativeSignature g i j a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

private def one (old : Book) := advance old 24 13 22 .lam .dupNeg false
private def two (old : Book) := advance (one old) 28 24 20 .lam .app false
private def three (old : Book) := advance (two old) 28 17 27 .lapp .dupNeg false
private def four (old : Book) := advance (three old) 32 28 21 .lapp .nfrcNeg false
private def five (old : Book) := advance (four old) 34 26 23 .dupPos .dupNeg false
private def six (old : Book) := advance (five old) 38 37 30 .dupPos .dupNeg true
private def seven (old : Book) := advance (six old) 37 36 31 .dupPos .dupNeg true

private def roundEvents (b : Book) :=
  [event b 13 22 .lam .dupNeg false,event (one b) 24 20 .lam .app false,
   event (two b) 17 27 .lapp .dupNeg false,event (three b) 28 21 .lapp .nfrcNeg false,
   event (four b) 26 23 .dupPos .dupNeg false,event (five b) 37 30 .dupPos .dupNeg true,
   event (six b) 36 31 .dupPos .dupNeg true]

def checkpoint (s : Owners) (k : Nat) := graphOf (decorate (geometry 0) (book s k))

private theorem move_twice (i : Nat) : FrontCopyOmegaLoop.move (FrontCopyOmegaLoop.move i) = i := by
  unfold FrontCopyOmegaLoop.move
  repeat' split
  all_goals omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 65536 in
/-- In the quotient the seven detailed physical events return to a checkpoint
    with the next source producer trees and next physical owner histories. -/
private theorem cycle (s : Owners) (k : Nat) (apart : s.left ≠ s.right) :
    Trace (Edge machine) (roundEvents (book s k)) (checkpoint s k) (checkpoint s.next (k+1)) := by
  let b := book s k
  have a := coloured (h := geometry 1) (g := geometry 0) (base := 24) (i := 13) (j := 22)
    (a := .lam) (b := .dupNeg) (d := false) b (by decide +kernel) rfl rfl rfl (by decide +kernel)
  have c := coloured (h := geometry 2) (g := geometry 1) (base := 28) (i := 24) (j := 20)
    (a := .lam) (b := .app) (d := false) (one b) (by decide +kernel) rfl rfl rfl (by decide +kernel)
  have d := coloured (h := geometry 3) (g := geometry 2) (base := 28) (i := 17) (j := 27)
    (a := .lapp) (b := .dupNeg) (d := false) (two b) (by decide +kernel) rfl rfl rfl (by decide +kernel)
  have e := coloured (h := geometry 4) (g := geometry 3) (base := 32) (i := 28) (j := 21)
    (a := .lapp) (b := .nfrcNeg) (d := false) (three b) (by decide +kernel) rfl rfl rfl (by decide +kernel)
  have f := coloured (h := geometry 5) (g := geometry 4) (base := 34) (i := 26) (j := 23)
    (a := .dupPos) (b := .dupNeg) (d := false) (four b) (by decide +kernel) rfl
    (by change some ((s.left == s.right) && _) = some false; simp [apart]) rfl (by decide +kernel)
  have h := coloured (h := geometry 6) (g := geometry 5) (base := 38) (i := 37) (j := 30)
    (a := .dupPos) (b := .dupNeg) (d := true) (five b) (by decide +kernel) rfl
    (by change some ((s.left == s.left) && (_ == _)) = some true; simp) rfl (by decide +kernel)
  have p := coloured (h := geometry 7) (g := geometry 6) (base := 37) (i := 36) (j := 31)
    (a := .dupPos) (b := .dupNeg) (d := true) (six b) (by decide +kernel) rfl
    (by change some ((s.left == s.left) && (_ == _)) = some true; simp) rfl (by decide +kernel)
  have returns : decorate (geometry 7) (seven b) =
      (decorate (geometry 0) (book s.next (k+1))).renameNodes FrontCopyOmegaLoop.move := by rfl
  change Edge _ _ _ (graphOf (decorate (geometry 7) (seven b))) at p
  rw [returns,← graphOf_rename _ _ _ move_twice move_twice] at p
  exact .cons a (.cons c (.cons d (.cons e (.cons f (.cons h (.cons p .nil))))))

private theorem projected (s : Owners) (k : Nat) :
    (roundEvents (book s k)).filterMap project =
      ([.crossing k,.operand k true,.operand k false] : List Shape).map (fun z => some z.producers) := by rfl

private theorem closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Scoped,Term.Closed]

def shapes (k : Nat) : List Shape := [.crossing k,.operand k true,.operand k false]

private theorem event_count (past fs : List Frame) : (events past fs).length = fs.length := by
  induction fs generalizing past with
  | nil => rfl
  | cons f fs ih => exact congrArg Nat.succ (ih (f::past))

private theorem justified {s : Shape} (pre : Steps (RefStep compareRequests) l seed r)
    (live : HistoryOracle.LiveFan r p n) (raw : ProducerBindingTransport.key r p n = some s.producers)
    (later : s ≠ .crossing 0) :
    SourceTableSemantics.Justifies reader omega r p n (compareRequests r p n) := by
  obtain ⟨id,hit⟩ := CompleteMeetingKeys.total closed pre live
  have named := (CompleteMeetingKeys.old_key_eq hit).symm.trans raw
  rw [SourcePlacementRecovery.placement,RefState.initialNet_of_steps pre] at named
  have choice : s.choice = some (compareRequests r p n) := by
    obtain ⟨px,ny⟩ := ProducerBindingTransport.key_iff.mp raw
    cases s with
    | crossing k =>
      have loc := OmegaDynamicCoverage.locate_iff.mpr ⟨RefState.source_of_steps closed pre,live,px,ny⟩
      rw [(OmegaDynamicCoverage.observed closed pre loc).2.2.2]
      rfl
    | operand k c =>
      have coords := OmegaFrozenHistory.coordinates_iff.mpr ⟨px,ny⟩
      have yes := (OmegaFrozenHistory.query_iff (moves := List.replicate k []) (bit := true) pre live coords).mpr
        ⟨rfl,rfl,rfl⟩
      rw [(FanBindingSearch.agreement closed pre ⟨_,yes⟩).2]
      cases c <;> rfl
  exact ⟨_,_,(ProducerEventFamilyExamples.selected_shape pre hit (s := s) named
    (fun eq => (later eq).elim)).mpr ⟨rfl,rfl,choice⟩⟩

/-- From a reached checkpoint, the next seven native frames are available
    under the report reader itself. Their three old-style names retain both
    causal trees, in the order crossing, argument operand, function operand. -/
theorem period (k : Nat) (pre : Steps (RefStep compareRequests) l seed r)
    (graph : graphOf (ProducerHistoryMachine.decode r) = checkpoint (generation k) (k+1)) :
    ∃ fs u, Trace (RefFire compareRequests) fs r u ∧ Trace (Fires reader omega) fs r u ∧
      graphOf (ProducerHistoryMachine.decode u) = checkpoint (generation (k+1)) (k+2) ∧
      fs.length = 7 ∧ (TraceSourceJoin.contacts r.past fs).map name = (shapes (k+1)).map (fun z => some z.producers) := by
  have run := cycle (generation k) (k+1) (FrontCopyOmegaLoop.distinct k)
  rw [← graph] at run
  obtain ⟨fs,u,tr,finish,exactEvents⟩ := ProducerEventReflection.reflect closed pre run
  have list := ((ProducerScheduleCoverage.project_trace tr).symm.trans (congrArg (List.filterMap project) exactEvents)).trans
    (projected (generation k) (k+1))
  refine ⟨fs,u,tr,?_,finish,(event_count r.past fs).symm.trans ((congrArg List.length exactEvents).trans rfl),list⟩
  apply SourceTableSemantics.realize tr
  intro c member
  obtain ⟨live,answer⟩ := TraceContactCommit.realized tr c member
  obtain ⟨_,reach⟩ := TraceSourceJoin.reached pre tr c member
  have position := List.mem_map_of_mem (f := name) member
  rw [list] at position
  obtain ⟨shape,atShape,raw⟩ := List.mem_map.mp position
  have later : shape ≠ .crossing 0 := by
    rintro rfl
    simp at atShape
  exact answer ▸ justified reach live raw.symm later

private def start := OmegaPrefixReplay.conservative 10
set_option maxRecDepth 65536 in
private theorem initial_graph : graphOf (ProducerHistoryMachine.decode start) = checkpoint (generation 0) 1 := by
  rfl

private theorem initial_path : Trace (Fires reader omega) start.past.reverse seed start :=
  ProducerEventFamilies.trace ProducerPortFamilyExamples.ten_steps

/-- Every iteration starts where the preceding one ended. The reference and
    the source report relation follow exactly the same native frames. -/
theorem reaches (k : Nat) :
    ∃ fs r, Trace (RefFire compareRequests) fs seed r ∧ Trace (Fires reader omega) fs seed r ∧
      graphOf (ProducerHistoryMachine.decode r) = checkpoint (generation k) (k+1) ∧ fs.length = 10+7*k := by
  induction k with
  | zero => exact ⟨_,start,OmegaPrefixReplay.conservative_trace 10,initial_path,initial_graph,by decide +kernel⟩
  | succ k ih =>
    obtain ⟨fs,r,native,visible,graph,size⟩ := ih
    obtain ⟨tail,u,next,yes,finish,count,_⟩ := period k native.steps graph
    exact ⟨fs++tail,u,native.append next,visible.append yes,finish,by simp [size,count,Nat.mul_succ,Nat.add_assoc]⟩

/-- Resolve the source leaves to the compiler's full syntax or fork names.
    Preserve every actual producer action, slot, and ordered pair of parents. -/
def completeTree (A : Placement) (t : Term) (g : Net Tag) :
    SocketCausality.Tree → Option (TotalProducerHistory.Tree CompiledSiteNames.Name)
  | .input obj => do
    let (id,tag) ← SocketCausality.resolve g obj
    return .input (← CompiledSiteNames.seed A t id tag)
  | .output action slot pos neg => do
    return .output action slot (← completeTree A t g pos) (← completeTree A t g neg)

/-- Recover the complete producer whenever both extractions succeed on the
    same native history. The input and placement may be arbitrary. -/
theorem reconstruct {g : Net Tag} {fs : List Frame} {i : Nat} {tag : Tag}
    (full : TotalProducerHistory.extract (CompiledSiteNames.seed A t) g fs i tag = some nm)
    (raw : SocketCausality.extract g fs i tag = some tree) : completeTree A t g tree = some nm := by
  induction fs generalizing i tag nm tree with
  | nil =>
    obtain ⟨_,rfl,_,hn⟩ := TotalProducerHistory.base_input full
    obtain ⟨_,rfl,_,loc⟩ := SocketCausality.base_input raw
    simp [completeTree,loc,hn]
  | cons f fs ih =>
    by_cases old : i < f.before.nextId
    · exact ih (TotalProducerHistory.old_input old full).2 (SocketCausality.old_input old raw).2
    · obtain ⟨_,_,_,_,_,pos,neg,rfl⟩ := TotalProducerHistory.born old full
      obtain ⟨_,_,_,_,_,pos',neg',rfl⟩ := SocketCausality.born old raw
      simp [completeTree,ih pos pos',ih neg neg']

def completeName (s : Shape) : Option CompleteMeetingKeys.Key := do
  let mk := completeTree (SourcePlacementRecovery.fromGraph OmegaAuditedOrigins.g) omega OmegaAuditedOrigins.g
  return (← mk s.producers.1,← mk s.producers.2)

theorem actual_name (pre : Steps (RefStep o) l seed r) (live : HistoryOracle.LiveFan r p n)
    (raw : ProducerBindingTransport.key r p n = some s.producers) :
    ∃ nm, CompleteMeetingKeys.key omega r p n = some nm ∧ completeName s = some nm ∧ Names nm s := by
  obtain ⟨nm,full⟩ := CompleteMeetingKeys.total closed pre live
  obtain ⟨a,b⟩ := CompleteMeetingKeys.key_iff.mp full
  obtain ⟨x,y⟩ := ProducerBindingTransport.key_iff.mp raw
  have left := reconstruct a x
  have right := reconstruct b y
  have legacy := (CompleteMeetingKeys.old_key_eq full).symm.trans raw
  rw [SourcePlacementRecovery.placement,RefState.initialNet_of_steps pre] at left right legacy
  exact ⟨nm,full,by simp [completeName,left,right],legacy⟩

/-- Each generation and both operand choices occur on a real schedule of the
    report reader. The complete native key is reconstructed from the source
    recursion and every prefix exposing it has exactly the selectable data. -/
theorem generation_reached (k : Nat) (s : Shape) (member : s ∈ shapes (k+1)) :
    ∃ fs r ps u c nm, Trace (Fires reader omega) fs seed r ∧ Trace (Fires reader omega) ps r u ∧
      c ∈ TraceSourceJoin.contacts r.past ps ∧ CompleteMeetingKeys.key omega c.state c.positive c.negative = some nm ∧
      completeName s = some nm ∧ Names nm s ∧
      ∀ {o j v p n}, Steps (RefStep o) j seed v → CompleteMeetingKeys.key omega v p n = some nm →
      ∀ xs w b, reader omega v p n xs w ∧ BindingChoice.select w = some b ↔
        xs = s.script ∧ w = s.rows ∧ s.choice = some b := by
  obtain ⟨fs,r,native,visible,graph,_⟩ := reaches k
  obtain ⟨ps,u,part,seen,_,_,list⟩ := period k native.steps graph
  have inList : some s.producers ∈ (TraceSourceJoin.contacts r.past ps).map name :=
    list ▸ List.mem_map_of_mem (f := fun z : Shape => some z.producers) member
  obtain ⟨c,atC,raw⟩ := List.mem_map.mp inList
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached native.steps part c atC
  obtain ⟨nm,full,src,named⟩ := actual_name pre (TraceContactCommit.realized part c atC).1 raw
  refine ⟨fs,r,ps,u,c,nm,visible,seen,atC,full,src,named,fun pre id _ _ _ =>
    ProducerEventFamilyExamples.selected_shape pre id named ?_⟩
  rintro rfl
  simp [shapes] at member

theorem all_generations (k : Nat) (s : Shape) (member : s ∈ shapes k) :
    ∃ fs r ps u c nm, Trace (Fires reader omega) fs seed r ∧ Trace (Fires reader omega) ps r u ∧
      c ∈ TraceSourceJoin.contacts r.past ps ∧ CompleteMeetingKeys.key omega c.state c.positive c.negative = some nm ∧
      completeName s = some nm ∧ Names nm s ∧
      ∀ {o j v p n}, Steps (RefStep o) j seed v → CompleteMeetingKeys.key omega v p n = some nm →
      ∀ xs w b, reader omega v p n xs w ∧ BindingChoice.select w = some b ↔
        xs = s.script ∧ w = s.rows ∧ s.choice = some b := by
  cases k with
  | succ k => exact generation_reached k s member
  | zero =>
    have known : s ∈ OmegaAuditedOrigins.nine := by
      simp [shapes] at member
      rcases member with rfl | rfl | rfl <;> decide
    obtain ⟨nm,c,mem,seen,full,uniform⟩ := ProducerEventFamilyExamples.nine_reports known
    obtain ⟨raw,found,match_⟩ := Option.bind_eq_some_iff.mp seen
    have tree : raw = s.producers := beq_iff_eq.mp (show (raw == s.producers) = true from
      List.find?_some (p := fun z : Shape => raw == z.producers) match_)
    have tr := OmegaPrefixReplay.conservative_trace 24
    obtain ⟨_,pre⟩ := TraceSourceJoin.reached (seed := seed) .nil tr c mem
    obtain ⟨nm',full',code,named⟩ := actual_name pre (TraceContactCommit.realized tr c mem).1
      (found.trans (congrArg some tree))
    cases Option.some.inj (full.symm.trans full')
    exact ⟨[],seed,_,_,c,nm,.nil,ProducerEventFamilyExamples.twenty_four_steps,mem,full,code,named,uniform⟩

/-- A single schedule, grouped at its actual checkpoints. Consecutive blocks
    share their full reference state and all prior frames. -/
theorem one_schedule :
    ∃ (states : Nat → RefState) (blocks : Nat → List Frame),
    Trace (Fires reader omega) start.past.reverse seed (states 0) ∧
    ∀ k, Trace (RefFire compareRequests) (blocks k) (states k) (states (k+1)) ∧
      Trace (Fires reader omega) (blocks k) (states k) (states (k+1)) ∧
      (blocks k).length = 7 ∧
      (TraceSourceJoin.contacts (states k).past (blocks k)).map name =
        (shapes (k+1)).map (fun z => some z.producers) := by
  classical
  let C (k : Nat) := {r : RefState // (∃ j, Steps (RefStep compareRequests) j seed r) ∧
    graphOf (ProducerHistoryMachine.decode r) = checkpoint (generation k) (k+1)}
  have next (k : Nat) (x : C k) :
      ∃ y : C (k+1), ∃ fs, Trace (RefFire compareRequests) fs x.val y.val ∧
        Trace (Fires reader omega) fs x.val y.val ∧ fs.length = 7 ∧
        (TraceSourceJoin.contacts x.val.past fs).map name = (shapes (k+1)).map (fun z => some z.producers) := by
    obtain ⟨_,prior⟩ := x.property.1
    obtain ⟨fs,u,native,visible,graph,length,names⟩ := period k prior x.property.2
    obtain ⟨_,prefix_,_⟩ := prior.labels
    exact ⟨⟨u,⟨_,(prefix_.append native).steps⟩,graph⟩,fs,native,visible,length,names⟩
  let init : C 0 := ⟨start,⟨_,(OmegaPrefixReplay.conservative_trace 10).steps⟩,initial_graph⟩
  let sequence : (k : Nat) → C k := Nat.rec (motive := C) init fun k x => (next k x).choose
  exact ⟨fun k => (sequence k).val,fun k => (next k (sequence k)).choose_spec.choose,
    initial_path,fun k => (next k (sequence k)).choose_spec.choose_spec⟩

private theorem points {R : α → α → Prop} (path : Steps R n s u) :
    ∃ visits : Nat → α, visits 0 = s ∧ visits n = u ∧ ∀ i, i < n → R (visits i) (visits (i+1)) := by
  induction path with
  | nil => exact ⟨fun _ => _,rfl,rfl,by omega⟩
  | cons edge _ ih =>
    obtain ⟨f,first,last_,steps_⟩ := ih
    refine ⟨fun | 0 => _ | i+1 => f i,rfl,last_,?_⟩
    intro i lt
    cases i with
    | zero => simpa only [first] using edge
    | succ j => exact steps_ j (by omega)

/-- Flatten the actual blocks of the single schedule into unit native fires.
    State number 10+7k is the start of its generation-(k+1) block. -/
theorem infinite :
    Schedule.InfiniteRun (Schedule.Unlabelled (Fires reader omega)) seed := by
  classical
  obtain ⟨states,blocks,head,tail⟩ := one_schedule
  have ten : start.past.reverse.length = 10 := by decide +kernel
  obtain ⟨prefix_,origin,join_,firstSteps⟩ := points (ten ▸ head.steps)
  have per (k : Nat) := points ((tail k).2.2.1 ▸ (tail k).2.1.steps)
  let stream (i : Nat) := if i < 10 then prefix_ i else
    (per ((i-10)/7)).choose ((i-10)%7)
  refine ⟨stream,origin,?_⟩
  intro i
  by_cases early : i+1 < 10
  · simp only [stream,if_pos (show i < 10 by omega),if_pos early]
    exact firstSteps i (by omega)
  by_cases lastEarly : i < 10
  · obtain rfl : i = 9 := by omega
    change Schedule.Unlabelled _ (prefix_ 9) ((per 0).choose 0)
    rw [(per 0).choose_spec.1,← join_]
    exact firstSteps 9 (by decide)
  simp only [stream,if_neg lastEarly,if_neg early]
  let k := (i-10)/7
  let j := (i-10)%7
  have stepAt := (per k).choose_spec.2.2 j (by dsimp [j]; omega)
  by_cases last : j = 6
  · have nextK : (i+1-10)/7 = k+1 := by dsimp [j,k] at *; omega
    have zero : (i+1-10)%7 = 0 := by dsimp [j] at *; omega
    change Schedule.Unlabelled _ ((per k).choose j) _
    rw [nextK,zero]
    have join : (per (k+1)).choose 0 = (per k).choose (j+1) :=
      (per (k+1)).choose_spec.1.trans (by simpa only [last] using (per k).choose_spec.2.1.symm)
    exact (congrArg (fun z => Schedule.Unlabelled (Fires reader omega) ((per k).choose j) z) join).mpr stepAt
  · have same : (i+1-10)/7 = k := by dsimp [j,k] at *; omega
    have more : (i+1-10)%7 = j+1 := by dsimp [j] at *; omega
    rw [same,more]
    exact stepAt

end S8S10.PortOrigin.ProducerOmegaPeriod
