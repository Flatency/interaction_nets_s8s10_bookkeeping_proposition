import S8S10.LampingWindowHistories

namespace S8S10.PortOrigin.LampingWindowBindings

open Lamping Lambda.Labelled
open LampingProjection (encode direction)
open LampingSourceTableReader (Window script markings)
open LampingPrefixObservation (Stage Parents Cells parentCells)
open LampingReferencePaths (SourceView)
open LampingContactReadings (Table)
open ProducerBindingTransport (Key)
open Schedule (Steps)

/-- Current addresses and the two earlier variable/binder mark pairs in each
    cell. Each port is interpreted on its own side of this particular split. -/
def WithParents (t : Term) (r : RefState) (p n : Nat) (xs : Table) (u : Term) (ms : Cells Parents) : Prop :=
  ∃ key pre post st a b, ProducerBindingTransport.key r p n = some key ∧ LampingContactAudit.Legal t (pre ++ post) ∧
    Window t r.initialNet key pre post st a b xs ∧ st.endpoint = some u ∧
    parentCells st.left st.right st.leftTail st.rightTail xs = ms

theorem exists_parents : (∃ ms, WithParents t r p n xs u ms) ↔ SourceView t r p n xs u := by
  rw [LampingSourceTableReader.window_iff]
  exact ⟨fun ⟨_,k,l,h,s,a,b,id_,ok,w,e,_⟩ => ⟨k,l,h,s,a,b,id_,ok,w,e⟩,
    fun ⟨k,l,h,s,a,b,id_,ok,w,e⟩ => ⟨_,k,l,h,s,a,b,id_,ok,w,e,rfl⟩⟩

/-- On a producer-only pair, remove the alternative reconstruction before
    specializing the source or expanding either producer tree. -/
private theorem producer_report (named : ProducerBindingTransport.key r p n = some key)
    (base : r.initialNet = g) (noFork : LampingReferencePaths.forkable g key = false)
    (seen : WithParents t r p n xs u ms) :
    ∃ pre post st, LampingRebasedHistory.resume t pre post g key = some st ∧
      st.cells g key = xs ∧ st.parents g key = ms := by
  obtain ⟨other,pre,post,st,a,b,found,_,win,_,marks⟩ := seen
  have same := Option.some.inj (found.symm.trans named)
  subst other
  rw [base] at win
  cases win with
  | producers built _ => exact ⟨_,_,_,built,rfl,marks⟩
  | fork _ _ decoded _ => simp [LampingReferencePaths.forkable,decoded] at noFork

namespace Repeated
open LampingContactPrefixes.Repeated (graph key coords origins)
open RepeatedSource (source innerAfter)
open RepeatedLocalHistory (underLambda)

/-- Across all source splits and native prefixes exposing the named call,
    there are exactly two residual layouts, with one set of marked parents.
    Both layouts are inhabited; the two calls have distinct binder marks. -/
theorem report (preRun : Steps (RefStep o) k RepeatedTrace.initial r)
    (named : ProducerBindingTransport.key r p n = some (key call)) :
    (∃ u, WithParents source r p n xs u ms) ↔
      (xs = coords (underLambda call) ∨ xs = coords (innerAfter call)) ∧ ms = origins call := by
  have base : r.initialNet = graph := RefState.initialNet_of_steps preRun
  have every {xs u ms} (w : WithParents source r p n xs u ms) :
      (xs = coords (underLambda call) ∨ xs = coords (innerAfter call)) ∧ ms = origins call := by
    have off : LampingReferencePaths.forkable graph (key call) = false := by cases call <;> decide +kernel
    obtain ⟨_,_,st,hit,rfl,rfl⟩ := producer_report named base off w
    exact LampingRebasedExamples.Repeated.histories (call := call) hit
  constructor
  · rintro ⟨_,hit⟩; exact every hit
  · rintro ⟨h,rfl⟩
    have ρ := (LampingRebasedExamples.Repeated.contact preRun named).mpr h
    obtain ⟨u,pr⟩ := (LampingContactAgreement.endpoint_exists RepeatedCoverageFrontier.closed).mp ρ
    obtain ⟨ms,window⟩ := exists_parents.mpr (Or.inl pr)
    exact ⟨u,(every window).2 ▸ window⟩

end Repeated

namespace Open
open Source (openSource)
open OpenLampingPinHistories (name)
open LampingContactPrefixes.Open (coords)

private abbrev graph := Trace.openStart.initialNet
def firstStage := (LampingPrefixObservation.stage openSource graph name []).get (by decide +kernel)
def origins := firstStage.parents graph name

private def agrees (st : Stage) := decide (∀ i j, st.parents graph name i j = origins i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : LampingRebasedHistory.audit openSource graph name 3 agrees = true := by decide +kernel

theorem report (preRun : Steps (RefStep o) k Trace.openStart r) (early : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) :
    (∃ u, WithParents openSource r p n xs u ms) ↔ xs = coords ∧ ms = origins := by
  have named := OpenLampingPinHistories.named_at_first preRun early live
  have base : r.initialNet = graph := RefState.initialNet_of_steps preRun
  have every {xs u ms} (w : WithParents openSource r p n xs u ms) : xs = coords ∧ ms = origins := by
    have off : LampingReferencePaths.forkable graph name = false := by decide +kernel
    obtain ⟨_,_,st,built,rfl,rfl⟩ := producer_report named base off w
    exact ⟨LampingRebasedExamples.Open.all_histories built,
      funext fun i => funext fun j => of_decide_eq_true (p := ∀ x y, st.parents graph name x y = origins x y)
        (LampingRebasedHistory.all_splits checked built) i j⟩
  constructor
  · rintro ⟨_,hit⟩; exact every hit
  · rintro ⟨rfl,rfl⟩
    obtain ⟨u,view⟩ := (LampingNamedBindingExamples.open_contact preRun early live).1
    obtain ⟨ms,hit⟩ := exists_parents.mpr view
    exact ⟨u,(every hit).2 ▸ hit⟩

private abbrev route (side : Bool) := script [] [] firstStage [] Source.innerRedex side

def observedMark (side i j : Bool) := do
  let z ← FiniteSourceHistory.run (FiniteSourceHistory.initial openSource) (route side)
  LampingSourceTableReader.markedPair z (Source.openOccurrence i j,Source.copyY i)

/-- The copy word of the *same* variable is longer when the enclosing
    substitution runs first. The binder comes from the same outer use. -/
theorem copy_words (side i j : Bool) : observedMark side i j = some
    (⟨Source.originalZ ++ [.body],if side then [Source.outerSite i,Source.innerSite j]
       else [Source.outerSite i,Source.innerSite j,Source.outerSite i]⟩,
     ⟨Source.originalY,[Source.outerSite i]⟩) := by
  cases side <;> cases i <;> cases j <;> decide +kernel

theorem same_binding :
    ∃ lab, lab.erase = encode Source.developed ∧
      (∀ side, History ((route side).map (List.map direction)) (initLabels (encode openSource)) lab) ∧
      ∀ i j k, ∃ varName binderName,
        LampingOccurrenceNames.atPath lab (Source.openOccurrence i j) = some varName ∧
        LampingOccurrenceNames.atPath lab (Source.copyY k) = some binderName ∧
        (LampingNamedBindings.owner Source.developed lab varName = some binderName ↔ i = k) := by
  have built : LampingRebasedHistory.resume openSource [] [] graph name = some firstStage := by
    rw [LampingRebasedHistory.empty_split]; exact (Option.some_get _).symm
  have win : Window openSource graph name [] [] firstStage [] Source.innerRedex (firstStage.cells graph name) :=
    .producers built (by decide +kernel)
  obtain ⟨lab,e,h⟩ := LampingWindowHistories.common_labels OpenPlacementResult.closed
    (show LampingContactAudit.Legal openSource ([] ++ []) from ⟨_,.nil _,.nil _,rfl⟩) win
    (by decide +kernel : firstStage.endpoint = some Source.developed)
  refine ⟨lab,e,h,fun i j k => ?_⟩
  have varAt : Source.subtermAt Source.developed (Source.openOccurrence i j) = some (.var 1) := by
    cases i <;> cases j <;> decide
  have binderAt : ∃ body, Source.subtermAt Source.developed (Source.copyY k) = some (.lam body) := by
    cases k <;> exact ⟨_,rfl⟩
  obtain ⟨body,atBinder⟩ := binderAt
  obtain ⟨v,hv⟩ := LampingOccurrenceNames.named (h false) e varAt
  obtain ⟨b,hb⟩ := LampingOccurrenceNames.named (h false) e atBinder
  refine ⟨v,b,hv,hb,(LampingNamedBindings.owner_iff (h false) hv hb).trans ?_⟩
  cases i <;> cases j <;> cases k <;> decide

end Open

end S8S10.PortOrigin.LampingWindowBindings
