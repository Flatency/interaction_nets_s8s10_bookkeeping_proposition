import S8S10.DeepForkReplay
import S8S10.ForkChainSpec
import S8S10.FanFreeReduction

namespace S8S10.PortOrigin.DeepForkCoverage

open DeepForkExample (source placement initial)
open Trace (Move)

private def next (r : RefState) (m : Move) : RefState :=
  ⟨contract nativeSignature r.net m.i m.j m.a m.b ((nativeRhs true m.a m.b).getD default),
   frameOf (fun _ _ _ => true) r m.i m.j m.a m.b :: r.past⟩

private def branch : Nat → Option (List (Nat × Bool))
  | 7 => some []
  | 8 => some [(7,false)]
  | 9 => some [(7,true)]
  | 10 => some [(7,true),(9,true)]
  | _ => none

private def seen (r : RefState) (p n : Nat) : Bool := Id.run do
  let some (f,older) := ThreeUseResidualBindings.pairBirth p n r.past | return false
  let some bs := branch f.negativeId | return false
  return LambdaCopyAncestry.spine f.positiveId older == some (11,bs) &&
    older.all fun e => f.negativeId != e.positiveId && f.negativeId != e.negativeId

private def inspect (r : RefState) (m : Move) :=
  !(m.a == .dupPos && m.b == .dupNeg) || seen r m.i m.j

private def free (r : RefState) := r.net.nodes.all fun cell => cell.2 != .dupPos && cell.2 != .dupNeg

/-- Stop at a fan-free net. Otherwise inspect every possible choice before
    exploring its successor. Exhausted fuel succeeds only on a clear net. -/
private def check : Nat → RefState → Bool
  | 0,r => free r || (First.moves r.net).isEmpty
  | k+1,r => free r || (First.moves r.net).all fun m => inspect r m && check k (next r m)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : check 15 initial = true := by decide +kernel

private theorem fork_info {id : Nat} (lookup : branch id = some bs) :
    ∃ d, Compiler.CompiledForks.rootLookup placement source id = some d ∧
      d.owner = [.fn] ∧ d.body = DeepForkExample.body ∧
      CompilerForkPath.linked initial.net (Compiler.CompiledForks.rootLookup placement source) bs id = true ∧
      ForkChainMeeting.rootFork initial.net source d.owner = some (CompilerForkPath.first bs id) := by
  let fork (n : Nat) := Compiler.CompiledForks.rootLookup placement source n
  by_cases a : id = 7 <;> try subst id
  · cases lookup
    exact ⟨(fork 7).get (by decide +kernel),rfl,rfl,rfl,rfl,rfl⟩
  by_cases b : id = 8 <;> try subst id
  · cases lookup
    exact ⟨(fork 8).get (by decide +kernel),rfl,rfl,rfl,rfl,rfl⟩
  by_cases c : id = 9 <;> try subst id
  · cases lookup
    exact ⟨(fork 9).get (by decide +kernel),rfl,rfl,rfl,rfl,rfl⟩
  by_cases d : id = 10 <;> try subst id
  · cases lookup
    exact ⟨(fork 10).get (by decide +kernel),rfl,rfl,rfl,rfl,rfl⟩
  unfold branch at lookup
  split at lookup <;> contradiction

private theorem located (pre : Schedule.Steps (RefStep o) k initial r) (live : HistoryOracle.LiveFan r p n)
    (hit : seen r p n = true) : (ForkChainMeeting.locate r p n).isSome := by
  unfold seen at hit
  cases found : ThreeUseResidualBindings.pairBirth p n r.past with
  | none => simp [found] at hit
  | some pair =>
    obtain ⟨f,older⟩ := pair
    cases branchHit : branch f.negativeId with
    | none => simp [found,branchHit] at hit
    | some bs =>
      simp only [found,branchHit,Id.run,pure,beq_iff_eq,Bool.and_eq_true,
        List.all_eq_true,bne_iff_ne] at hit
      obtain ⟨spine,clean⟩ := hit
      obtain ⟨d,fork,owner,body,linked,root⟩ := fork_info branchHit
      have sourceHit := RefState.source_of_steps DeepForkExample.closed pre
      have input := RefState.initialNet_of_steps pre
      have lookup := funext (SourcePlacementRecovery.fork_of_steps DeepForkExample.closed pre)
      have object : (syntaxLocations initial.net [] (.port 0 0) source).lookup (.lambda 11) = some [.arg] :=
        DeepForkExample.ancestry.1
      unfold ForkChainMeeting.locate
      rw [found]
      change ((LambdaCopyAncestry.spine f.positiveId older).bind _).isSome
      rw [spine]
      change (r.source?.bind _).isSome
      rw [sourceHit,input,lookup]
      rw [Option.bind_some]
      change (syntaxLocations (compileRoot placement source) [] (.port 0 0) source).lookup (.lambda 11) = some [.arg] at object
      rw [object]
      change ((Compiler.CompiledForks.rootLookup placement source f.negativeId).bind _).isSome
      rw [fork]
      dsimp only [Option.bind]
      rw [if_pos ⟨live,clean,linked,root,rfl,owner,by rw [body]; rfl⟩]
      rfl

private theorem free_sound (h : free r) : FanFree r.net := by
  intro i t mem
  simpa using List.all_eq_true.mp h (i,t) mem

private theorem check_sound (fuel : Nat) {r : RefState} (ok : check fuel r)
    (run : Schedule.Steps (RefStep (fun _ _ _ => true)) k r u)
    (live : HistoryOracle.LiveFan u p n) : seen u p n = true := by
  have notFree {k : Nat} {r u : RefState} (run : Schedule.Steps (RefStep (fun _ _ _ => true)) k r u)
      (live : HistoryOracle.LiveFan u p n) (freeHere : free r = true) : False := by
    obtain ⟨fs,path,_⟩ := run.labels
    exact ((FanFree.trace (free_sound freeHere) path).1 p .dupPos live.2.1).1 rfl
  induction fuel generalizing r k with
    | zero =>
      have freeHere := Bool.eq_false_iff.mpr (notFree run live)
      have no : First.moves r.net = [] := by simpa [check,freeHere] using ok
      cases run with
      | nil =>
        have enabled := (First.mem_moves _ (⟨p,n,.dupPos,.dupNeg⟩ : Move)).mpr live
        simp [no] at enabled
      | cons edge _ =>
        obtain ⟨f,e⟩ := edge
        cases e with
        | @fire i j a b _ pair _ =>
          have enabled := (First.mem_moves _ (⟨i,j,a,b⟩ : Move)).mpr pair
          simp [no] at enabled
    | succ fuel ih =>
      have freeHere := Bool.eq_false_iff.mpr (notFree run live)
      have every : ∀ m ∈ First.moves r.net, inspect r m = true ∧ check fuel (next r m) = true := by
        simpa [check,freeHere,List.all_eq_true] using ok
      cases run with
      | nil =>
        have h := (every ⟨p,n,.dupPos,.dupNeg⟩ ((First.mem_moves ..).mpr live)).1
        simpa [inspect] using h
      | cons edge rest =>
        obtain ⟨f,e⟩ := edge
        cases e with
        | @fire i j a b rhs pair selected =>
          let m : Move := ⟨i,j,a,b⟩
          have child := (every m ((First.mem_moves ..).mpr pair)).2
          simp only [next,m,selected,Option.getD_some] at child
          exact ih child rest

private abbrev ann : Oracle := fun _ _ _ => true

private theorem hits (pre : Schedule.Steps (RefStep ann) k initial r)
    (live : HistoryOracle.LiveFan r p n) : ∃ m, ForkChainMeeting.locate r p n = some m :=
  Option.isSome_iff_exists.mp (located pre live (check_sound 15 checked pre live))

private theorem transport
    (agree : ∀ {k r p n}, Schedule.Steps (RefStep ann) k initial r →
      HistoryOracle.LiveFan r p n → other r p n = true)
    (pre : Schedule.Steps (RefStep ann) k initial r) :
    Schedule.Trace (RefFire other) fs r u ↔ Schedule.Trace (RefFire ann) fs r u := by
  constructor
  · intro path
    induction path generalizing k with
    | nil => exact .nil
    | cons e _ ih =>
      have step := OracleTransport.fire e ann (fun _ _ live => (agree pre live).symm)
      exact .cons step (ih (pre.snoc ⟨_,step⟩))
  · intro path
    exact OracleTransport.trace path pre (fun reach _ _ live => agree reach live)

private theorem candidate (pre : Schedule.Steps (RefStep ann) k initial r) (live : HistoryOracle.LiveFan r p n) :
    FrontCopyFanHistory.compareRequests r p n = true := by
  obtain ⟨_,hit⟩ := hits pre live
  exact (ForkChainMeeting.classified DeepForkExample.closed pre hit).2

/-- Before the scheduler chooses which principals to fire, every live fan
    pair has a recovered chain and a marked source witness for ANN. -/
theorem all_pairs (pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) k initial r)
    (live : HistoryOracle.LiveFan r p n) :
    (∃ m, ForkChainMeeting.locate r p n = some m) ∧ ForkChainSpec.Evidence source r p n true := by
  obtain ⟨fs,path,_⟩ := pre.labels
  obtain ⟨m,hit⟩ := hits ((transport candidate .nil).mp path).steps live
  exact ⟨⟨m,hit⟩,(ForkChainSpec.chain_iff DeepForkExample.closed pre).mp
    (ForkChainMeeting.classified DeepForkExample.closed pre hit).1⟩

/-- The same complete set of finite native frame traces is admitted for
    each source-history provider and every history-dependent fallback. -/
theorem traces (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (fallback : Oracle) :
    Schedule.Trace (RefFire (ForkChainSpec.oracle provide fallback)) fs initial r ↔
    Schedule.Trace (RefFire FrontCopyFanHistory.compareRequests) fs initial r := by
  apply Iff.trans (transport (other := ForkChainSpec.oracle provide fallback) ?_ .nil)
    (transport candidate .nil).symm
  intro k u p n pre live
  obtain ⟨m,hit⟩ := hits pre live
  exact ForkChainSpec.oracle_of_supported provide DeepForkExample.closed pre (.inr
    ((ForkChainSpec.chain_iff DeepForkExample.closed pre).mp (ForkChainMeeting.classified DeepForkExample.closed pre hit).1))

/-- Lift any finite run of the quotient physical machine. The matching
    reference history retains every charge and covers every live fan pair. -/
theorem physical (path : Schedule.Trace (Fire FrontCopyMachine.machine) cs
    (graphOf (FrontCopyMachine.implementation.initial placement source)) target) :
    ∃ fs r, Schedule.Trace (RefFire FrontCopyFanHistory.compareRequests) fs initial r ∧
      cs = fs.map GroupedReferenceProjection.charge ∧ graphOf (FrontCopyReplay.decode r) = target ∧
      (∀ p n, HistoryOracle.LiveFan r p n → ForkChainSpec.Evidence source r p n true) ∧
      ∀ provide fallback, Schedule.Trace (RefFire (ForkChainSpec.oracle provide fallback)) fs initial r := by
  have start : FrontCopyReplay.decode initial = FrontCopyMachine.implementation.initial placement source :=
    FrontCopyReplay.decode_initial placement DeepForkExample.closed
  obtain ⟨fs,r,run,paid,rep,_,_⟩ := FrontCopyPrefixRead.lift DeepForkExample.closed
    (A := placement) .nil (start ▸ path)
  exact ⟨fs,r,run,paid,rep,fun _ _ live => (all_pairs run.steps live).2,
    fun provide fallback => (traces provide fallback).mpr run⟩

end S8S10.PortOrigin.DeepForkCoverage
