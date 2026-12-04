import S8S10.OpenEnclosingCopies
import S8S10.OpenHistoryMeeting
import S8S10.BindingChoice

namespace S8S10.PortOrigin.OpenCopyCoordinates

open Source (Addr)
open OpenLocalHistory (Window initial expected window shellWindow watch)
open FiniteSourceHistory (Reach)

/-- Repeated appearances of one source use still name a single branch.
    Neither an absent use nor a mixture of both branches names a copy. -/
def branch (site : Bool → Addr) (trail : List Addr) : Option Bool :=
  match trail.contains (site false), trail.contains (site true) with
  | true,false => some false
  | false,true => some true
  | _,_ => none

/-- Start with an actual leaf in a saved source window. Resolve its lexical
    owner, then inspect the two marks separately. The input contains no
    expected pair of coordinates or wiring choice. -/
def read (w : Window) (p : Addr) : Option (Bool × Bool) := do
  let owner ← Source.binderAt w.term.erase p
  let binder ← RepeatedSource.markAt w.term owner
  let leaf ← RepeatedSource.markAt w.term p
  guard (binder.origin == Source.originalY && leaf.origin == Source.originalZ ++ [.body])
  let row ← branch Source.outerSite binder.copies
  let variableRow ← branch Source.outerSite leaf.copies
  guard (variableRow == row)
  let col ← branch Source.innerSite leaf.copies
  return (row,col)

private def valid (s : Development.Marked) := [false,true].all fun i =>
  (shellWindow s i).all fun w => [false,true].all fun j => read w (expected i j).occurrence == some (i,j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid_initial : FiniteSourceHistory.check valid 12 initial = true := by decide +kernel

private theorem snoc (pre : Reach a s) (edge : FiniteSourceHistory.step s p = some t) : Reach a t := by
  induction pre with
  | refl => exact .cons edge (.refl _)
  | cons first _ ih => exact .cons first (ih edge)

private theorem saved {s : Development.Marked} (reached : Reach initial s)
    (found : watch s i moves = some (some w)) :
    ∃ u, Reach initial u ∧ shellWindow u i = some w := by
  induction moves generalizing s with
  | nil => cases found
  | cons p ps ih =>
    cases hs : FiniteSourceHistory.step s p with
    | none => simp [watch,hs] at found
    | some t =>
      have next := snoc reached hs
      cases hw : watch t i ps with
      | none => simp [watch,hs,hw] at found
      | some rest =>
        by_cases born : OpenLocalHistory.birth s p i = true
        · cases h : shellWindow t i with
          | none =>
            have eq : rest = some w := by simpa [watch,hs,hw,born,h] using found
            exact ih next (hw.trans (congrArg some eq))
          | some v =>
            have eq : v = w := by simpa [watch,hs,hw,born,h] using found
            exact ⟨t,next,eq ▸ h⟩
        · have eq : rest = some w := by simpa [watch,hs,hw,born] using found
          exact ih next (hw.trans (congrArg some eq))

theorem window_reachable (hit : window moves i = some w) :
    ∃ u, Reach initial u ∧ shellWindow u i = some w := by
  have observed : watch initial i moves = some (some w) := by
    cases h : watch initial i moves with
    | none => simp [window,h] at hit
    | some o => exact congrArg some (by simpa [window,h] using hit)
  exact saved (.refl _) observed

theorem read_window (hit : window moves i = some w) (j : Bool) :
    read w (expected i j).occurrence = some (i,j) := by
  obtain ⟨u,path,atWindow⟩ := window_reachable hit
  have bits (b : Bool) : b ∈ [false,true] := by cases b <;> decide
  have ok := List.all_eq_true.mp (FiniteSourceHistory.check_sound valid_initial path) i (bits i)
  simp only [atWindow,Option.all_some] at ok
  exact beq_iff_eq.mp (List.all_eq_true.mp ok j (bits j))

/-- Take the two windows from independently chosen finite scripts. They can
    even have different actual insertion trails for the selected variable. -/
theorem across (first : OpenLocalHistory.Exposes xs) (second : OpenLocalHistory.Exposes ys) (i j : Bool) :
    (window xs i).bind (fun w => read w (expected i j).occurrence) = some (i,j) ∧
    (window ys i).bind (fun w => read w (expected i j).occurrence) = some (i,j) := by
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (first i)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (second i)
  exact ⟨ha ▸ read_window ha j,hb ▸ read_window hb j⟩

/-- Recover the coordinates of each wire reported at the physical sockets.
    The intermediate witness supplies its window and variable position. -/
def atCell (moves : List Addr) (r : RefState) (p n : Nat) (i j : Bool) : Option (List (Bool × Bool)) := do
  let wires ← OpenHistoryMeeting.probe moves r p n i j
  wires.mapM fun wire => do
    let row ← branch Source.outerSite [wire.outerUse]
    let w ← window moves row
    read w wire.occurrence

theorem physical (pre : Schedule.Steps (RefStep o) k Trace.openStart r)
    (first : Trace.NoEarlierFan r) (pair : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (seen : OpenLocalHistory.Exposes moves) :
    (∀ i j, atCell moves r p n i j = some [(i,j)]) ∧
      BindingChoice.select (atCell moves r p n) = some false := by
  have each (i j) : atCell moves r p n i j = some [(i,j)] := by
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (seen i)
    have branchAt : branch Source.outerSite [(expected i j).outerUse] = some i := by
      cases i <;> cases j <;> decide
    simp [atCell,OpenHistoryMeeting.physical_wires pre first pair seen,branchAt,hw,read_window hw]
  refine ⟨each,BindingChoice.select_by_occupancy false (fun i j => by rw [each]; rfl) ?_⟩
  intro i j
  simp [BindingChoice.binding,each,Patch.supports_comm]

end S8S10.PortOrigin.OpenCopyCoordinates
