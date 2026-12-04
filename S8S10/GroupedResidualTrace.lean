import S8S10.GroupedReferenceObligation
import S8S10.FanStackDepth

namespace S8S10.PortOrigin.GroupedResidualObservation

open GroupedSelfLive (src place nf)
open GroupedSelfBlocked (stop p n)
open GroupedSelfConsequences (seed)
open SourceTableSemantics (Reader Fires Justifies)
open ReachableSourceReference (closedInputs TerminalResult)
open SourceDecisionView (Covered Site)
open Schedule (Trace Unlabelled MaximalRun)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

/-- The site bit is false for (28,39), true for (29,45). It chooses the
    order only. The independent bits x and y choose the first and second patches. -/
def move_ (site : Bool) : S8S10.PortOrigin.Trace.Move := ⟨p site,n site,.dupPos,.dupNeg⟩
def patch (r : RefState) (site choice : Bool) := NativeCoverageTree.next (fun _ _ _ => choice) r (move_ site)
def frame (r : RefState) (site choice : Bool) := frameOf (fun _ _ _ => choice) r (p site) (n site) .dupPos .dupNeg
def first (site x : Bool) := patch stop site x
def both (site x y : Bool) := patch (first site x) (!site) y
def leftChoice (site x y : Bool) := if site then y else x
private def ordinary : Oracle := fun _ _ _ => true
def last (site x y : Bool) := Nat.repeat (ReferenceDriver.tick ordinary) 16 (both site x y)
def tailFrames (site x y : Bool) := (last site x y).past.reverse.drop (both site x y).past.length
def suffix (site x y : Bool) :=
  frame stop site x :: frame (first site x) (!site) y :: tailFrames site x y
def frames (site x y : Bool) := GroupedSelfBlocked.frames ++ suffix site x y

theorem other_live (site x : Bool) : HistoryOracle.LiveFan (first site x) (p (!site)) (n (!site)) := by
  cases site <;> cases x <;> decide +kernel

theorem native_tail (site x y : Bool) :
    Trace (RefFire ordinary) (tailFrames site x y) (both site x y) (last site x y) := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix ordinary 16 (both site x y)
  obtain ⟨fs,path,_⟩ := pre.labels
  change Trace (RefFire ordinary) fs (both site x y) (last site x y) at path
  have eq : tailFrames site x y = fs := by
    rw [tailFrames,FixedReference.past_of_trace path,List.reverse_append,List.reverse_reverse,
      ← List.length_reverse (as := (both site x y).past),List.drop_left]
  exact eq.symm ▸ path

theorem no_more_fans (site x y : Bool) :
    TraceSourceJoin.contacts (both site x y).past (tailFrames site x y) = [] := by
  cases site <;> cases x <;> cases y <;> rfl

theorem terminal (site x y : Bool) : NoActivePair nativeSignature (last site x y).net := by
  apply (ref_terminal_iff ordinary _).mp
  apply ReferenceDriver.next_none.mp
  apply Option.isNone_iff_eq_none.mp
  cases site <;> cases x <;> cases y <;> decide +kernel

/-- A COMM at either of the two sites adds six interactions on these
    complete native continuations. -/
theorem length (site x y : Bool) : (frames site x y).length =
    37 + (if x then 0 else 6) + (if y then 0 else 6) := by
  cases site <;> cases x <;> cases y <;> decide +kernel

theorem bare (site x y : Bool) : Readback.graphRoot? (graphOf (last site x y).net) =
    if leftChoice site x y then some nf else none := by
  cases site <;> cases x <;> cases y <;> decide +kernel

/-- A COMM at (28,39) leaves a blocked root path, regardless of which
    site ran first or which patch was chosen at (29,45). The unkeyed
    depth test even allows either exit when following a positive fan. -/
theorem blocked (site x y : Bool) (wrong : leftChoice site x y = false) :
    FanStackDepth.feasible (last site x y).net 4 0 (.pin 0) = false := by
  cases site <;> cases x <;> cases y <;> first | contradiction | decide +kernel

private theorem denotes_iff {r : RefState} {d : Bool}
    (plain : Readback.graphRoot? (graphOf r.net) = if d then some nf else none)
    (met : SoleFanAncestry.separate r.past = false)
    (off : d = false → FanStackDepth.feasible r.net 4 0 (.pin 0) = false) (v : Term) :
    ResidualRequestReadback.observation.denotes r v ↔ d = true ∧ v = nf := by
  change RetainedRoot.atRoot (graphOf r.net) (IntervalRoot.shared ResidualRequestAlignment.keyAt r) v ↔ _
  cases d with
  | true =>
    rw [RetainedRoot.atRoot,plain]
    exact ⟨fun h => ⟨rfl,h.symm⟩,fun h => h.2.symm⟩
  | false =>
    rw [RetainedRoot.atRoot,plain]
    change (IntervalRoot.shared ResidualRequestAlignment.keyAt r v) ↔ false = true ∧ v = nf
    simp only [Bool.false_eq_true,false_and,iff_false,IntervalRoot.shared,met,if_false]
    rintro ⟨fuel,got⟩
    rw [FanStackDepth.no_keyed_read (off rfl) (ResidualRequestAlignment.keyAt r) fuel] at got
    contradiction

private theorem past_met (site x y : Bool) : SoleFanAncestry.separate (last site x y).past = false := by
  cases site <;> cases x <;> cases y <;> decide +kernel

set_option maxHeartbeats 300000

theorem retained (site x y : Bool) (v : Term) :
    ResidualRequestReadback.observation.denotes (last site x y) v ↔ leftChoice site x y = true ∧ v = nf :=
  denotes_iff (bare site x y) (past_met site x y) (blocked site x y) v

theorem fire {R : Reader} (active : HistoryOracle.LiveFan r (p site) (n site))
    (allowed : Justifies R src r (p site) (n site) d) :
    Fires R src r (frame r site d) (patch r site d) := by
  apply SourceTableSemantics.of_justified
    (NativeCoverageTree.next_fire (o := fun _ _ _ => d) (m := move_ site) ((First.mem_moves ..).mpr active))
  intro b bit
  exact (Option.some.inj bit : d = b) ▸ allowed

theorem suffix_if {R : Reader} (allowed : Justifies R src stop (p site) (n site) x)
    (next : Justifies R src (first site x) (p (!site)) (n (!site)) y) :
    Trace (Fires R src) (suffix site x y) stop (last site x y) := by
  refine .cons (fire (GroupedSelfBlocked.live site) allowed) (.cons (fire (other_live site x) next)
    (SourceTableSemantics.realize (native_tail site x y) ?_))
  intro c mem
  change c ∈ TraceSourceJoin.contacts (both site x y).past (tailFrames site x y) at mem
  simp [no_more_fans] at mem

end S8S10.PortOrigin.GroupedResidualObservation
