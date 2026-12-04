import S8S10.OpenHistoryExtension
import S8S10.IncompatibleSourceWindows
import S8S10.SourceHistoryCompatibility

namespace S8S10.PortOrigin.OpenJointHistory

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (run)
open OpenLocalHistory (Window initial window Exposes expected)
open OpenHistoryExtension (oneRow RowsSeen)

/-- After the shared root contraction, perform the two residual contractions in
    the selected order. Each address is in the current source tree. -/
def interleave (first : Bool) : List Addr :=
  oneRow first ++ [Source.copyY (!first) ++ [.body]]

/-- These are equalities of complete windows, including the absolute location,
    the marked binder and every marked node of its body. -/
theorem exact_windows (first i : Bool) :
    window (interleave first) i = window (oneRow i) i := by
  cases first <;> cases i <;> decide

theorem exposes (first : Bool) : Exposes (interleave first) := by
  intro i
  rw [exact_windows]
  exact OpenHistoryExtension.separate_prefixes.1 i

/-- Both permutations reach the same marked tree, via ordinary source beta steps. -/
theorem common_endpoint : ∃ t, Source.openSource.Reduces t.erase ∧
    ∀ first, run initial (interleave first) = some t := by
  obtain ⟨t,leg,red⟩ := (exposes false).legal
  refine ⟨t,red,?_⟩
  intro first
  have same : run initial (interleave first) = run initial (interleave false) := by
    cases first <;> decide
  exact same.trans leg

/-- For any individually reported rows, either interleaving reconstructs all
    four physical wire lists. Only COMM preserves the resulting binding. -/
theorem physical_table (seen : RowsSeen moves)
    (pre : Schedule.Steps (RefStep o) k Trace.openStart r)
    (earliest : Trace.NoEarlierFan r) (pair : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (first : Bool) :
    (∀ i j, OpenHistoryMeeting.probe (interleave first) r p n i j =
      OpenHistoryMeeting.probe (moves i) r p n i j ∧
      OpenHistoryMeeting.probe (interleave first) r p n i j = some [expected i j]) ∧
    ∀ choice, PreservesBinding (OpenHistoryMeeting.binding (interleave first) r p n) choice ↔
      choice = false := by
  refine ⟨?_, OpenHistoryMeeting.requires_comm pre earliest pair (exposes first)⟩
  intro i j
  have joint := OpenHistoryMeeting.physical_wires pre earliest pair (exposes first) i j
  exact ⟨joint.trans (OpenHistoryExtension.physical_cells pre earliest pair seen i j).symm, joint⟩

/-- The left row comes from copying a developed operand. The right row comes
    from contracting the inner redex after the root has copied the operand. -/
def mixed (i : Bool) : List Addr := if i then oneRow true else OpenLocalHistory.innerFirst

theorem mixed_seen : RowsSeen mixed := by intro i; cases i <;> decide

/-- Exact copy trails read from both leaves of each independently saved window. -/
theorem mixed_trails (i j : Bool) :
    OpenLocalHistory.rawTrail (mixed i) i j =
      some ([Source.outerSite i, Source.innerSite j] ++ (if i then [Source.outerSite i] else [])) := by
  cases i <;> cases j <;> decide

private def leftLeaf (i : Bool) (w : Window) : Option (List Addr) := do
  let leaf ← RepeatedSource.markAt w.term (expected i false).occurrence
  return leaf.copies

private theorem trail_report (hit : OpenLocalHistory.rawTrail xs i false = some trail) :
    SourceHistoryCompatibility.report OpenHistoryExtension.event leftLeaf initial xs i =
      some (some trail) := by
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp
    (show (window xs i).bind (leftLeaf i) = some trail from hit)
  unfold window at hw
  rw [OpenHistoryExtension.watch_eq_firstEvent] at hw
  simp [SourceHistoryCompatibility.report,hw,h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Even retaining just the copy trail of one leaf per row makes this pair
    incompatible. The depth certificate covers every finite legal history. -/
theorem no_common_trails (xs : List Addr) :
    ¬ ∀ i, OpenLocalHistory.rawTrail xs i false = OpenLocalHistory.rawTrail (mixed i) i false := by
  intro both
  let desired (i : Bool) := some ([Source.outerSite i, Source.innerSite false] ++
    (if i then [Source.outerSite i] else []))
  have rows (i : Bool) : SourceHistoryCompatibility.report OpenHistoryExtension.event
      leftLeaf initial xs i = some (desired i) := trail_report ((both i).trans (mixed_trails i false))
  have exhausted : FiniteSourceHistory.check (fun _ => true) 12 initial = true := by decide +kernel
  have yes := (SourceHistoryCompatibility.search_exhausted exhausted).mpr ⟨xs,rows⟩
  have no : (SourceHistoryCompatibility.search OpenHistoryExtension.event leftLeaf desired 12 initial).isSome
      = false := by decide +kernel
  rw [no] at yes
  contradiction

theorem no_common_windows (xs : List Addr) :
    ¬ ∀ i, window xs i = window (mixed i) i := by
  intro both
  exact no_common_trails xs fun i => by simp only [OpenLocalHistory.rawTrail, both i]

end S8S10.PortOrigin.OpenJointHistory
