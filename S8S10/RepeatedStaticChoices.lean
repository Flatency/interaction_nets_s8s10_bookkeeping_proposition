import S8S10.RepeatedLocalFanKey
import S8S10.RepeatedIdentityCoverage
import S8S10.RepeatedPinRead

namespace S8S10.PortOrigin.RepeatedStaticChoices

open Schedule (Steps Trace)
open RepeatedTrace (initial)
open RepeatedSource (source)
open RepeatedCoverageFrontier (closed)
open RepeatedAllScheduleContacts (donor)
open RepeatedLocalFanKey (here sample)
open GroupedRequestMachine (Record)
open GroupedRequestOrigins (Label)
open ExtendedSourceMachine (Read Fires)
open FrontCopyFanHistory (compareRequests)
open HistoryOracle (LiveFan)
open SourceTableSemantics (Justifies)

attribute [local irreducible] RepeatedAllScheduleContacts.donor

/-- The original lexical binder and cut carried by one principal. -/
def view (r : Record) : Option (Source.Addr × Source.Addr) :=
  (r.bind Label.request).map fun q => (ResidualRequests.originalBinder q.owner,q.cut)

/-- The binary rule reads only the original binder address on each side. -/
def sameBinder : Option Source.Addr → Option Source.Addr → Bool
  | some p, some n => p == n
  | _, _ => false

def choose (p n : Record) : Bool :=
  sameBinder ((view p).map Prod.fst) ((view n).map Prod.fst)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_choice : ∀ i : Fin 6,
    choose (sample i).positive (sample i).negative = decide (i ≠ 0) := by decide +kernel

theorem native_choice (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n) :
    choose (FrontCopyReplay.records r p .dupPos) (FrontCopyReplay.records r n .dupNeg) =
      compareRequests r p n := by
  obtain ⟨i,hit,classed⟩ := RepeatedAllScheduleContacts.live_class pre live
  change choose (here r p n).positive (here r p n).negative = _
  rw [RepeatedLocalFanKey.key_of_producer pre hit,sample_choice,
    RepeatedAllScheduleContacts.decision pre live classed]

/-- On every strict prefix of this input, a legal script of length at most
    one justifies the static decision, and every justified decision equals it. -/
theorem strict_choice (path : Trace (Fires source) fs initial r) (live : LiveFan r p n) :
    let b := choose (FrontCopyReplay.records r p .dupPos) (FrontCopyReplay.records r n .dupNeg)
    (∃ xs rows, xs.length ≤ 1 ∧ Read source r p n xs rows ∧ BindingChoice.select rows = some b) ∧
      ∀ d, Justifies Read source r p n d ↔ d = b := by
  have pre := ((SourceTableSemantics.explained_iff ExtendedSourceMachine.compatible closed
    (.nil (s := initial))).mp path).1.steps
  obtain ⟨xs,rows,bound,old,sel⟩ := (SourceReadMachine.bounded_iff (A := RepeatedTrace.placement)
    closed pre).mp (RepeatedIdentityCoverage.covered pre live)
  have read : Read source r p n xs rows := Or.inl (Or.inl old)
  rw [native_choice pre live]
  refine ⟨⟨xs,rows,bound,read,sel⟩,fun d => ⟨?_,?_⟩⟩
  · rintro ⟨_,_,obs,pick⟩
    exact (ExtendedSourceMachine.compatible.agrees closed pre obs pick).symm
  · rintro rfl
    exact ⟨_,_,read,sel⟩

/-- Each canonical contact has a strict prefix and its own selected source table. -/
theorem donor_certificate (i : Fin 6) :
    (∃ fs, Trace (Fires source) fs initial (donor i).state) ∧
    LiveFan (donor i).state (donor i).positive (donor i).negative ∧
    Justifies Read source (donor i).state (donor i).positive (donor i).negative (decide (i ≠ 0)) := by
  obtain ⟨_,pre⟩ := RepeatedAllScheduleContacts.donor_reached i
  obtain ⟨fs,native,_⟩ := pre.labels
  have strict := (RepeatedPinRead.pool (.nil (s := initial)) native).1
  have live := RepeatedAllScheduleContacts.donor_live i
  exact ⟨⟨fs,strict⟩,live,((strict_choice strict live).2 _).mpr (sample_choice i).symm⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Even the cut is identical in each collision, and the two lookups succeed. -/
theorem one_sided_collisions :
    (view (sample 0).positive).isSome = true ∧ view (sample 0).positive = view (sample 1).positive ∧
    (view (sample 0).negative).isSome = true ∧ view (sample 0).negative = view (sample 4).negative := by
  decide +kernel

/-- The indicated single principal, with both binder and cut, has opposite
    source-justified answers on two strict prefixes of the same input. -/
theorem one_side_insufficient (positive : Bool) (policy : Option (Source.Addr × Source.Addr) → Bool) :
    ¬ ∀ {fs r p n b}, Trace (Fires source) fs initial r → LiveFan r p n →
      Justifies Read source r p n b →
      policy (view (if positive then FrontCopyReplay.records r p .dupPos
        else FrontCopyReplay.records r n .dupNeg)) = b := by
  intro valid
  have atSample (i : Fin 6) :
      policy (view (if positive then (sample i).positive else (sample i).negative)) = decide (i ≠ 0) := by
    obtain ⟨⟨_,path⟩,live,obs⟩ := donor_certificate i
    exact valid path live obs
  cases positive with
  | false =>
    have zero := atSample 0
    have four := atSample 4
    simp only [Bool.false_eq_true,if_false] at zero four
    rw [one_sided_collisions.2.2.2] at zero
    exact Bool.noConfusion (zero.symm.trans four)
  | true =>
    have zero := atSample 0
    have one := atSample 1
    simp only [if_true] at zero one
    rw [one_sided_collisions.2.1] at zero
    exact Bool.noConfusion (zero.symm.trans one)

end S8S10.PortOrigin.RepeatedStaticChoices
