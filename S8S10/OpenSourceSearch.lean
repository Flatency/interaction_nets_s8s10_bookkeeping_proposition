import S8S10.OpenSourceTable
import S8S10.OpenHistoryExtension
import S8S10.SourceHistorySearch
import S8S10.ExtendedSourceAudit
import S8S10.SourceTableSearch
import S8S10.RepeatedNextOriginTable

namespace S8S10.PortOrigin.OpenSourceSearch

open OpenLocalHistory (initial Exposes)
open OpenSourceTable (Read table)
open ProducerBindingTransport (key)
open FrontCopyFanHistory (compareRequests)
open Trace (openMeet openStart)

private abbrev find (budget : Nat) := SourceHistorySearch.search OpenHistoryExtension.event budget initial

private theorem exposes_iff : SourceHistorySearch.Exposes OpenHistoryExtension.event initial xs ↔ Exposes xs := by
  apply forall_congr'
  intro i
  simp only [OpenLocalHistory.window,OpenHistoryExtension.watch_eq_firstEvent]
  cases FiniteSourceHistory.firstEvent (OpenHistoryExtension.event i) initial xs with
  | none => simp
  | some w => cases w <;> simp

private def located (r : RefState) (p n : Nat) :=
  r.source? = some Source.openSource ∧ r.initialNet = openStart.net ∧
    HistoryOracle.LiveFan r p n ∧ key r p n = key openMeet 18 23

private instance (r p n) : Decidable (located r p n) := by
  unfold located HistoryOracle.LiveFan ActiveAt Net.HasWire
  infer_instance

/-- Search for both saved lambda windows along one finite legal expansion.
    The patch is selected from the lexical wires of the returned script. -/
def lookup (m : Nat) : SourcePrefixReplay.Lookup := fun r p n =>
  if located r p n then (find m).bind (fun xs => BindingChoice.select (table xs openMeet 18 23)) else none

private theorem selected (xs) (seen : Exposes xs) :
    BindingChoice.select (table xs openMeet 18 23) = some false :=
  OpenSourceTable.selects (Trace.open_reachable compareRequests) Trace.open_no_earlier Trace.open_active seen

theorem lookup_iff (src : r.source? = some t) :
    lookup m r p n = some b ↔ ∃ xs rows, xs.length ≤ m ∧ Read t r p n xs rows ∧ BindingChoice.select rows = some b := by
  constructor
  · intro hit
    unfold lookup at hit
    split at hit
    next yes =>
      obtain ⟨xs,found,pick⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨small,exposed⟩ := SourceHistorySearch.search_sound found
      obtain ⟨source,base,live,same⟩ := yes
      have named : (key openMeet 18 23).isSome = true := by decide +kernel
      obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp named
      exact ⟨xs,_,small,⟨Option.some.inj (src.symm.trans source),base,live,⟨k,same.trans hk,hk⟩,
        exposes_iff.mp exposed,rfl⟩,pick⟩
    next => contradiction
  · rintro ⟨xs,rows,small,⟨rfl,base,live,⟨_,current,canonical⟩,seen,rfl⟩,pick⟩
    have loc : located r p n := ⟨src,base,live,current.trans canonical.symm⟩
    obtain ⟨ys,found⟩ := Option.isSome_iff_exists.mp
      (SourceHistorySearch.search_iff.mpr ⟨xs,small,exposes_iff.mpr seen⟩)
    have other := exposes_iff.mp (SourceHistorySearch.search_sound found).2
    simpa only [lookup,if_pos loc,found,Option.bind_some] using (selected ys other).trans ((selected xs seen).symm.trans pick)

def search : SourceTableSearch.Search Read := ⟨lookup,fun ct pre => lookup_iff (RefState.source_of_steps ct pre)⟩

def combined : SourceTableSearch.Search OpenSourceTable.withOpen :=
  (⟨ExtendedSourceAudit.lookup,ExtendedSourceAudit.lookup_iff⟩ : SourceTableSearch.Search _).union
    search ExtendedSourceMachine.compatible OpenSourceTable.compatible

/-- Two source contractions suffice at every first exposure of the open
    counterexample, regardless of where the native scheduler exposed it. -/
theorem two_steps (pre : Schedule.Steps (RefStep o) k openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) : lookup 2 r p n = some false := by
  have ct : Source.openSource.Closed := (no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)
  have src := RefState.source_of_steps (A := Source.openPlace) ct pre
  have seen := OpenLocalHistory.orders_expose.1
  exact (lookup_iff src).mpr ⟨OpenLocalHistory.innerFirst,_,by decide,OpenSourceTable.first_read pre first live seen,
    OpenSourceTable.selects pre first live seen⟩

/-- The combined proof-side lookup finds the same source-supported COMM
    for every first native exposure at this source budget. -/
theorem combined_first (pre : Schedule.Steps (RefStep o) k openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) : combined.lookup 2 r p n = some false := by
  have native := OpenFirstTerminalTransport.before_replay (First.before_of_history pre first) compareRequests
  have ct : Source.openSource.Closed := (no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)
  obtain ⟨xs,rows,small,h,pick⟩ := (search.exact_iff (A := Source.openPlace) ct native).mp (two_steps pre first live)
  exact (combined.exact_iff (A := Source.openPlace) ct native).mpr ⟨xs,rows,small,Or.inr h,pick⟩

/-- Use the same reader and physical interval theorem on a waiting residual
    of the repeated call. The actual source script supplies its search bound. -/
theorem repeated_after_comm (past : Schedule.Trace (ExtendedSourceMachine.Fires RepeatedSource.source)
    fs RepeatedTrace.initial r) (comm : ∃ f ∈ fs, f.action.pairing = some false) (live : HistoryOracle.LiveFan r p n) :
    ∃ m, combined.lookup m r p n = some true ∧
      ∃ f u, SourceTableCrossing.Crosses OpenSourceTable.withOpen RepeatedSource.source r p n true f u := by
  have ct := RepeatedCoverageFrontier.closed
  have prior := ((SourceTableSemantics.explained_iff ExtendedSourceMachine.compatible ct
    (.nil (s := RepeatedTrace.initial))).mp past).1
  obtain ⟨xs,wires,_,h,_,_,pick⟩ := RepeatedNextOriginTable.recover prior comm live
  have before := SourceTableSemantics.mono_trace (Q := OpenSourceTable.withOpen) (fun h => Or.inl h) past
  exact ⟨xs.length,(combined.exact_iff ct prior.steps).mpr ⟨xs,_,Nat.le_refl _,Or.inl h,pick⟩,
    (SourceTableCrossing.crosses_iff OpenSourceTable.union_compatible ct before live).mpr ⟨xs,_,Or.inl h,pick⟩⟩

/-- For this reader the bound of two is sharp: one source contraction has
    not yet exposed both rows in any schedule. -/
theorem one_insufficient (r : RefState) (p n : Nat) : lookup 1 r p n = none := by
  have tooEarly : find 1 = none := by decide +kernel
  simp [lookup,tooEarly]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem canonical_gain :
    ExtendedSourceAudit.lookup 2 openMeet 18 23 = none ∧ combined.lookup 2 openMeet 18 23 = some false := by
  have old : ExtendedSourceAudit.lookup 2 openMeet 18 23 = none := by decide +kernel
  exact ⟨old,combined_first (Trace.open_reachable compareRequests) Trace.open_no_earlier Trace.open_active⟩

end S8S10.PortOrigin.OpenSourceSearch
