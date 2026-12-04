import S8S10.LampingNamedBindings

namespace S8S10.PortOrigin.LampingNamedBindingExamples

open Lamping Lambda.Labelled
open LampingProjection (encode direction)
open LampingOccurrenceNames (atPath)
open LampingNamedBindings (namedTable owner)
open LampingReferencePaths (SourceView)

namespace Repeated
open RepeatedSource (source innerAfter binderPath variablePath inputI afterInner)

/-- Contract the outer application, then both calls, then both inner
    redexes. The parameter selects which caller runs first in each round. -/
def cuts (rightFirst : Bool) : List Lambda.Path :=
  let first := (innerAfter rightFirst).map direction
  let second := (innerAfter (!rightFirst)).map direction
  [[],first,second,first,second]

def finish (rightFirst : Bool) : LTerm :=
  ((initLabels (encode source)).replay (cuts rightFirst)).get (by cases rightFirst <;> decide +kernel)

theorem history (order : Bool) : History (cuts order) (initLabels (encode source)) (finish order) :=
  replay_history (Option.some_get _).symm

theorem reversed_calls : finish false = finish true := by decide +kernel

def binderWord : Bool → Bool → LampingNamedBindings.EdgeName
  | false,false => [3,4,6,18]
  | false,true => [3,4,6,19]
  | true,false => [3,10,18]
  | true,true => [3,10,19]

theorem source_and_copies (order i j : Bool) :
    (((initLabels (encode source)).subterm (inputI.map direction)).bind (·.label.lastAtom)) = some 20 ∧
    (((finish order).subterm ((binderPath i j).map direction)).bind (·.label.lastAtom)) = some 20 ∧
    atPath (finish order) (binderPath i j) = some (binderWord i j) := by
  cases order <;> cases i <;> cases j <;> decide +kernel

/-- The variable and the proposed binder are independently selected.
    In particular, keeping the same inner use across calls is insufficient. -/
theorem lexical (order i j k l : Bool) :
    ∃ a, atPath (finish order) (variablePath i j) = some a ∧
      (owner afterInner.erase (finish order) a = some (binderWord k l) ↔ i = k ∧ j = l) := by
  have endAt : (finish order).erase = encode afterInner.erase := by cases order <;> decide +kernel
  obtain ⟨body,q,split,lam,use⟩ := LexicalSubterm.binder_iff.mp
    ((RepeatedSource.lexical_iff i j i j).mpr ⟨rfl,rfl⟩)
  have leaf : Source.subtermAt afterInner.erase (variablePath i j) = some (.var (q.count .body)) := by
    rw [split,LampingProjection.descend lam]
    exact use
  obtain ⟨a,va⟩ := LampingOccurrenceNames.named (history order) endAt leaf
  exact ⟨a,va,(LampingNamedBindings.owner_iff (history order) va (source_and_copies order k l).2.2).trans
    (RepeatedSource.lexical_iff i j k l)⟩

end Repeated

/-- Both residual layouts of the repeated-call contact have a source
    witness. Every labelled history at any such endpoint selects ANN. -/
theorem repeated_contact (path : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (named : ProducerBindingTransport.key r p n = some (LampingContactPrefixes.Repeated.key call)) :
    (∀ cut ∈ [RepeatedLocalHistory.underLambda call, RepeatedSource.innerAfter call],
      ∃ u, SourceView RepeatedSource.source r p n (LampingContactPrefixes.Repeated.coords cut) u) ∧
    ∀ xs u, SourceView RepeatedSource.source r p n xs u →
      ∀ ps lab, History ps (initLabels (encode RepeatedSource.source)) lab → lab.erase = encode u →
        BindingChoice.select (namedTable lab xs) = some true := by
  have ct := RepeatedCoverageFrontier.closed
  constructor
  · intro cut mem
    have layouts := LampingRebasedExamples.Repeated.contact (xs := LampingContactPrefixes.Repeated.coords cut) path named
    obtain ⟨u,view⟩ := (LampingContactAgreement.endpoint_exists ct).mp (layouts.mpr (by
      simp at mem
      rcases mem with rfl | rfl <;> simp))
    exact ⟨u,.inl view⟩
  · intro xs u view ps lab hist endAt
    rw [LampingNamedBindings.choice ct view hist endAt]
    have base : r.initialNet = LampingContactPrefixes.Repeated.graph := RefState.initialNet_of_steps path
    apply LampingRebasedExamples.Repeated.ann path named
    apply (LampingContactAgreement.endpoint_exists ct).mpr
    refine ⟨u,LampingReferencePaths.producer_view named ?_ view⟩
    rw [base]
    cases call <;> decide +kernel

/-- Every first exposure of the open-binding contact has a witness. All
    four cells remain occupied after lossless translation to source words. -/
theorem open_contact (path : Schedule.Steps (RefStep o) k Trace.openStart r)
    (early : Trace.NoEarlierFan r) (live : HistoryOracle.LiveFan r p n) :
    (∃ u, SourceView Source.openSource r p n LampingContactPrefixes.Open.coords u) ∧
    ∀ xs u, SourceView Source.openSource r p n xs u →
      ∀ ps lab, History ps (initLabels (encode Source.openSource)) lab → lab.erase = encode u →
        BindingChoice.select (namedTable lab xs) = some false := by
  have ct := OpenPlacementResult.closed
  have named := OpenLampingPinHistories.named_at_first path early live
  constructor
  · obtain ⟨u,view⟩ := (LampingContactAgreement.endpoint_exists ct).mp
      ((LampingRebasedExamples.Open.first path early live).mpr rfl)
    exact ⟨u,.inl view⟩
  · intro xs u view ps lab hist endAt
    rw [LampingNamedBindings.choice ct view hist endAt]
    have base : r.initialNet = Trace.openStart.initialNet := RefState.initialNet_of_steps path
    have pr := LampingReferencePaths.producer_view named (by rw [base]; decide +kernel) view
    rw [(LampingRebasedExamples.Open.first path early live).mp ((LampingContactAgreement.endpoint_exists ct).mpr ⟨u,pr⟩)]
    decide +kernel

end S8S10.PortOrigin.LampingNamedBindingExamples
