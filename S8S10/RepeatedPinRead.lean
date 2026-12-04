import S8S10.RepeatedStrictCrossing
import S8S10.SourceTablePin

namespace S8S10.PortOrigin.RepeatedPinRead

open Schedule (Trace Steps)
open RepeatedTrace (initial placement)
open RepeatedSource (source)
open RepeatedCoverageFrontier (closed)
open RepeatedAllScheduleContacts (donor producer classify)
open SourceTablePin (Window)
open HistoryOracle (LiveFan)
open FrontCopyFanHistory (compareRequests)
open ExtendedSourceMachine (Read Fires)
open OnePrincipalCorrespondence (fanPrincipal)

attribute [local irreducible] RepeatedAllScheduleContacts.donor RepeatedAllScheduleContacts.producer

/-- The positive principal alone locates one of the six source sites.
    Equality of the opposing principal is recovered by the finite-join
    theorem, even if the two prefixes have different lengths. -/
theorem index_iff (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n) (i : Fin 6) :
    fanPrincipal .pos r p n = some (producer i).1 ↔ classify r p n = some i := by
  have named := ProducerBindingTransport.key_iff.mp (RepeatedAllScheduleContacts.named_at i)
  constructor
  · intro pos
    obtain ⟨_,old⟩ := RepeatedAllScheduleContacts.donor_reached i
    obtain ⟨both,_⟩ := OnePrincipalCorrespondence.waiting closed pre old live
      (RepeatedAllScheduleContacts.donor_live i) pos (show fanPrincipal .pos _ _ _ = _ from named.1)
    exact RepeatedAllScheduleContacts.classify_iff.mpr
      (ProducerBindingTransport.key_iff.mpr ⟨pos,(both .neg).trans named.2⟩)
  · intro idx
    exact (ProducerBindingTransport.key_iff.mp (RepeatedAllScheduleContacts.classify_iff.mp idx)).1

private theorem sample (i : Fin 6) : ∃ w : Window,
    w.side = .pos ∧ w.producer = (producer i).1 ∧ w.script.length ≤ 1 ∧ w.Supported Read placement source := by
  obtain ⟨k,prior⟩ := RepeatedAllScheduleContacts.donor_reached i
  have live := RepeatedAllScheduleContacts.donor_live i
  have hit := RepeatedIdentityCoverage.covered prior live
  obtain ⟨xs,rows,bound,read,sel⟩ := (SourceReadMachine.bounded_iff (A := placement) closed prior).mp hit
  let w : Window := ⟨.pos,(producer i).1,xs,rows⟩
  have named := (ProducerBindingTransport.key_iff.mp (RepeatedAllScheduleContacts.named_at i)).1
  exact ⟨w,rfl,rfl,bound,k,_,_,_,prior,live,named,Or.inl (Or.inl read),Option.isSome_iff_exists.mpr ⟨_,sel⟩⟩

/-- Choose the source tables once. The subsequent schedules cannot affect
    their scripts, the order of their cells or any dynamic binder marks. -/
noncomputable def window (i : Fin 6) : Window := (sample i).choose

private theorem matches_iff (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n) :
    (window i).matches r p n ↔ classify r p n = some i := by
  have spec := (sample i).choose_spec
  simp only [window,Window.matches,spec.1,spec.2.1]
  exact index_iff pre live i

theorem pool (pre : Steps (RefStep compareRequests) k initial r) (path : Trace (RefFire compareRequests) fs r u) :
    Trace (Fires source) fs r u ∧ ∀ c ∈ TraceSourceJoin.contacts r.past fs,
      ∃ i : Fin 6, (window i).matches c.state c.positive c.negative ∧ (window i).script.length ≤ 1 ∧
        Read source c.state c.positive c.negative (window i).script (window i).rows ∧
        BindingChoice.select (window i).rows = some c.answer ∧
        ∀ j, (window j).matches c.state c.positive c.negative → j = i := by
  let ws := List.ofFn window
  have ready w (mem : w ∈ ws) : Window.Supported w Read placement source := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact (sample i).choose_spec.2.2.2
  have covered : SourceTablePin.CoveredBy ws r fs := by
    intro c mem
    obtain ⟨_,here⟩ := TraceSourceJoin.reached pre path c mem
    have live := (TraceContactCommit.realized path c mem).1
    obtain ⟨i,_,idx⟩ := RepeatedAllScheduleContacts.live_class here live
    exact ⟨window i,List.mem_ofFn.mpr ⟨i,rfl⟩,(matches_iff here live).mpr idx⟩
  obtain ⟨strict,allRows⟩ := SourceTablePin.replay ExtendedSourceMachine.compatible closed ready pre path covered
  refine ⟨strict,?_⟩
  intro c mem
  obtain ⟨_,here⟩ := TraceSourceJoin.reached pre path c mem
  have live := (TraceContactCommit.realized path c mem).1
  obtain ⟨i,_,idx⟩ := RepeatedAllScheduleContacts.live_class here live
  have pin := (matches_iff here live).mpr idx
  obtain ⟨read,choice⟩ := allRows c mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩) pin
  exact ⟨i,pin,(sample i).choose_spec.2.2.1,read,choice,
    fun j alt => Option.some.inj (((matches_iff here live).mp alt).symm.trans idx)⟩

end S8S10.PortOrigin.RepeatedPinRead
