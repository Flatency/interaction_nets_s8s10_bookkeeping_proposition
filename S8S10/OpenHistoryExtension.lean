import S8S10.OpenHistoryMeeting
import S8S10.SourceHistoryPrefix

namespace S8S10.PortOrigin.OpenHistoryExtension

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (run step log firstEvent)
open OpenLocalHistory (Window watch window initial birth shellWindow positive negative expected wires)

/-- The event that exposes a row is tested at the actual contraction. -/
def event (i : Bool) (s : Marked) (p : Addr) (t : Marked) : Option Window :=
  if birth s p i then shellWindow t i else none

/-- Replay from a checkpoint, retaining the first window even after its shell disappears.
    The outer option rejects illegal addresses, including those after a saved window. -/
def resume (i : Bool) (s : Marked) (saved : Option Window) :
    List Addr → Option (Marked × Option Window)
  | [] => some (s, saved)
  | p :: ps => do
    let t ← step s p
    resume i t (saved.orElse fun _ => event i s p t) ps

theorem resume_append (i s saved front tail) :
    resume i s saved (front ++ tail) =
      (resume i s saved front).bind (fun (t, w) => resume i t w tail) := by
  induction front generalizing s saved with
  | nil => rfl
  | cons p ps ih => cases hs : step s p <;> simp [resume, hs, ih]

private theorem watch_cons (hs : step s p = some t) :
    watch s i (p :: ps) =
      (watch t i ps).map (fun later => (event i s p t).orElse (fun _ => later)) := by
  cases hb : birth s p i <;> cases hl : watch t i ps <;> simp [watch, hs, hl, hb, event]

theorem resume_spec (i s saved ps) :
    resume i s saved ps = do
      let t ← run s ps
      let w ← watch s i ps
      return (t, saved.orElse fun _ => w) := by
  induction ps generalizing s saved with
  | nil => cases saved <;> rfl
  | cons p ps ih =>
    cases hs : step s p with
    | none => simp [resume, run, watch, hs]
    | some t =>
      rw [watch_cons hs]
      cases hr : run t ps <;> cases hw : watch t i ps <;> cases saved <;>
        cases he : event i s p t <;> simp [resume, run, hs, ih, hr, hw, he]

theorem watch_eq_firstEvent (i s ps) :
    watch s i ps = firstEvent (event i) s ps := by
  unfold firstEvent
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    cases hs : step s p with
    | none => simp [watch, log, hs]
    | some t =>
      rw [watch_cons hs, ih]
      cases hl : log (event i) t ps <;> cases he : event i s p t <;>
        simp [log, hs, hl, he]

/-- Every legal extension preserves the exact saved record, including its original
    address, marked lambda, and substitution trails. -/
theorem window_persists (prefixRun : run initial front = some s)
    (hit : window front i = some w) (suffixRun : run s tail = some t) :
    window (front ++ tail) i = some w := by
  obtain ⟨saved, hw, rfl⟩ := Option.bind_eq_some_iff.mp (show
    (watch initial i front).bind id = some w from hit)
  rw [watch_eq_firstEvent] at hw
  simp [window, watch_eq_firstEvent, FiniteSourceHistory.firstEvent_kept prefixRun suffixRun hw]

/-- One row's saved window suffices for its two source cells. -/
theorem row_wires (hit : window moves i = some w) (j : Bool) :
    wires moves (positive i) (negative j) = some [expected i j] := by
  have logged := hit
  unfold window at logged
  rw [watch_eq_firstEvent, firstEvent] at logged
  cases hl : log (event i) initial moves with
  | none => simp [hl] at logged
  | some saved =>
    have hw : saved.head? = some w := by simpa [hl] using logged
    obtain ⟨front,p,tail,s,t,_,hfront,hs,he⟩ :=
      (FiniteSourceHistory.mem_log_iff hl).mp (List.mem_of_head? hw)
    have endpoint : run initial (front ++ [p]) = some t := by
      simp [FiniteSourceHistory.run_append, hfront, run, hs]
    have reached := FiniteSourceHistory.reach_of_run endpoint
    have shell : shellWindow t i = some w := by
      cases hb : birth s p i <;> simp [event, hb] at he
      exact he
    have cells := OpenLocalHistory.frame_wires reached shell j
    cases i <;> change ((window moves _).bind _) = _ <;> rw [hit] <;> exact congrArg some cells

/-- Each outer row may be supplied by its own finite execution. -/
def RowsSeen (moves : Bool → List Addr) : Prop :=
  ∀ i, (window (moves i) i).isSome = true

theorem RowsSeen.legal (seen : RowsSeen moves) (i : Bool) :
    ∃ t, run initial (moves i) = some t ∧ Source.openSource.Reduces t.erase := by
  have found := seen i
  rw [window, watch_eq_firstEvent, firstEvent] at found
  have legal := FiniteSourceHistory.log_legal (emit := event i) (moves i) initial
  cases hl : log (event i) initial (moves i) with
  | none => simp [hl] at found
  | some saved =>
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (by simpa [hl] using legal.symm)
    exact ⟨t, ht, (FiniteSourceHistory.reach_of_run ht).erase⟩

theorem RowsSeen.append {s t : Bool → Marked} {tail : Bool → List Addr} (seen : RowsSeen moves)
    (prefixRun : ∀ i, run initial (moves i) = some (s i))
    (suffixRun : ∀ i, run (s i) (tail i) = some (t i)) :
    RowsSeen (fun i => moves i ++ tail i) := by
  intro i
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (seen i)
  exact Option.isSome_iff_exists.mpr ⟨w, window_persists (prefixRun i) hw (suffixRun i)⟩

theorem cells (seen : RowsSeen moves) (i j : Bool) :
    wires (moves i) (positive i) (negative j) = some [expected i j] := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (seen i)
  exact row_wires hw j

theorem requires_comm (seen : RowsSeen moves) (choice : Bool) :
    PreservesBinding (fun i j => OpenLocalHistory.binding (moves i) i j) choice ↔
      choice = false := by
  have full (i j) : OpenLocalHistory.binding (moves i) i j := by
    simp [OpenLocalHistory.binding, cells seen]
  cases choice
  · simp [PreservesBinding, Patch.supports_comm, full]
  · exact ⟨fun h => False.elim ((by decide : ¬ Patch.supports true false true)
      ((h false true).mpr (full false true))), by intro h; contradiction⟩

/-- Naming the slots at the physical meeting gives the same independently observed cells. -/
theorem physical_cells (pre : Schedule.Steps (RefStep o) k Trace.openStart r)
    (first : Trace.NoEarlierFan r) (pair : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (seen : RowsSeen moves) (i j : Bool) :
    OpenHistoryMeeting.probe (moves i) r p n i j = some [expected i j] := by
  have origins := (First.open_first o (First.before_of_history pre first) pair).2
  unfold OpenHistoryMeeting.probe
  rw [origins]
  have hp : First.openOrigins.pos.get i = positive i := by cases i <;> rfl
  have hn : First.openOrigins.neg.get j = negative j := by cases j <;> rfl
  change wires (moves i) (First.openOrigins.pos.get i) (First.openOrigins.neg.get j) = _
  rw [hp, hn]
  exact cells seen i j

theorem physical_requires_comm (pre : Schedule.Steps (RefStep o) k Trace.openStart r)
    (first : Trace.NoEarlierFan r) (pair : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (seen : RowsSeen moves) (choice : Bool) :
    PreservesBinding (fun i j => OpenHistoryMeeting.binding (moves i) r p n i j) choice ↔
      choice = false := by
  have eq (i j) : OpenHistoryMeeting.binding (moves i) r p n i j =
      OpenLocalHistory.binding (moves i) i j := by
    simp [OpenHistoryMeeting.binding, OpenLocalHistory.binding, physical_cells pre first pair seen,
      cells seen]
  simpa only [eq] using requires_comm seen choice

/-- Two incompatible second moves expose opposite rows. Each script ends before
    the other row has a saved window. -/
def oneRow (i : Bool) : List Addr := [[], Source.copyY i ++ [.body]]

theorem separate_prefixes : RowsSeen oneRow ∧ ∀ i, window (oneRow i) (!i) = none := by
  constructor <;> intro i <;> cases i <;> decide

end S8S10.PortOrigin.OpenHistoryExtension
