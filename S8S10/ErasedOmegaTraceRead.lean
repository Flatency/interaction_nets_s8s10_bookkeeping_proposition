import S8S10.TraceBindingTables
import S8S10.ErasedOmegaWindows

namespace S8S10.PortOrigin.ErasedOmegaTraceRead

open ErasedOmegaWindows (state placement inArgument)
open ErasedOmegaCertificate (source closed)
open Source (Addr)
open FiniteSourceHistory (initial run step)
open FrontCopyFanHistory (compareRequests)
open TraceSourceJoin (contacts)
open SourceHistoryJoin (Contact)
open Schedule (Trace Terminal)

abbrev terminalState := state 27
def frames := terminalState.past.reverse
def pairs := contacts [] frames

theorem path : Trace (RefFire compareRequests) frames (refInit placement source) terminalState := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 27 (refInit placement source)
  obtain ⟨fs,tr,_⟩ := pre.labels
  have hist := FixedReference.past_of_trace tr
  have eq : frames = fs := by
    simpa only [refInit,List.append_nil,List.reverse_reverse] using congrArg List.reverse hist
  exact eq ▸ tr

private theorem source_at (c : Contact) (mem : c ∈ pairs) : c.state.source? = some source :=
  TraceSourceJoin.source_at closed (.nil (s := refInit placement source)) path c mem

private def middle := (run (initial source) inArgument).get (by decide)
private def erased := (run (initial source) [[]]).get (by decide)
private def probe (c : Contact) := FanBindingPrefix.probe c.state c.positive c.negative

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem events : pairs.map (fun c => (c.state.past.length,c.answer)) =
    [(9,false),(10,true),(11,true),(18,false),(19,true),(20,true)] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem phases : pairs.all (fun c =>
    let early := c.state.past.length < 18
    (probe c (initial source) == (if early then some c.answer else none)) &&
    (probe c middle == (if early then none else some c.answer)) &&
    (probe c erased).isNone) = true := by decide +kernel

private theorem seen_inside (c : Contact) (mem : c ∈ pairs) : c.seen inArgument := by
  have src := source_at c mem
  have mid : run (initial source) inArgument = some middle := rfl
  apply (FanBindingPrefix.observe_iff src).mpr
  refine ⟨⟨_,mid⟩,?_⟩
  have reports := List.all_eq_true.mp phases c mem
  by_cases early : c.state.past.length < 18
  · have initialRead : probe c (initial source) = some c.answer := by
      simpa [early] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp reports).1).1
    exact ⟨[],inArgument,rfl,(FanBindingPrefix.probe_iff src (xs := []) rfl).mp initialRead⟩
  · have laterRead : probe c middle = some c.answer := by
      simpa [early] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp reports).1).2
    exact ⟨inArgument,[],by simp,(FanBindingPrefix.probe_iff src mid).mp laterRead⟩

private theorem late : ∃ c ∈ pairs, c.state.past.length = 18 := by
  obtain ⟨c,mem,eq⟩ := List.mem_map.mp (show (18,false) ∈ pairs.map (fun c => (c.state.past.length,c.answer)) by
    rw [events]; decide)
  exact ⟨c,mem,(Prod.mk.inj eq).1⟩

private theorem root_misses (c : Contact) (mem : c ∈ pairs) (at18 : c.state.past.length = 18) :
    ¬ c.seen [[]] := by
  have src := source_at c mem
  have data := List.all_eq_true.mp phases c mem
  have before : probe c (initial source) = none := by
    simpa [at18] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp data).1).1
  have after_ : probe c erased = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp data).2
  intro seen
  obtain ⟨front,back,eq,wit⟩ := ((FanBindingPrefix.observe_iff src).mp seen).2
  cases front with
  | nil =>
    have hit := (FanBindingPrefix.probe_iff src (xs := []) rfl).mpr wit
    exact Option.noConfusion (before.symm.trans hit)
  | cons p ps =>
    obtain ⟨rfl,h⟩ := List.cons.inj eq.symm
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h
    have hit := (FanBindingPrefix.probe_iff src (show run (initial source) [[]] = some erased from rfl)).mpr wit
    exact Option.noConfusion (after_.symm.trans hit)

/-- Exactly those legal source histories that first contract in the
    argument account for every fan in the entire 27-frame execution. -/
theorem history_iff (xs : List Addr) :
    (∀ c ∈ pairs, c.seen xs) ↔ (∃ u, run (initial source) xs = some u) ∧ ∃ tail, xs = [.arg] :: tail := by
  constructor
  · intro all
    obtain ⟨c,mem,depth⟩ := late
    have src := source_at c mem
    have seen := all c mem
    obtain ⟨u,legal⟩ := ((FanBindingPrefix.observe_iff src).mp seen).1
    refine ⟨⟨_,legal⟩,?_⟩
    cases xs with
    | nil =>
      exact (root_misses c mem depth (FanBindingPrefix.retained src
        (xs := []) (ys := [[]]) (u := erased) rfl seen)).elim
    | cons p ps =>
      obtain ⟨s,fire,tail⟩ := Option.bind_eq_some_iff.mp legal
      have red := FiniteSourceHistory.mem_redexAddresses.mpr ⟨s,fire⟩
      have only : FiniteSourceHistory.redexAddresses (initial source) = [[],[.arg]] := by decide
      rw [only] at red
      rcases List.mem_cons.mp red with rfl | arg
      · have last : s = erased := Option.some.inj (fire.symm.trans rfl)
        subst s
        have len := SourceExhaustion.length_of_check (accept := fun _ => true) (fuel := 0)
          (by decide : FiniteSourceHistory.check _ 0 erased = true) tail
        obtain rfl : ps = [] := by simpa using len
        exact (root_misses c mem depth seen).elim
      · exact ⟨ps,by rw [List.mem_singleton.mp arg]⟩
  · rintro ⟨⟨u,legal⟩,ys,rfl⟩ c mem
    exact FanBindingPrefix.retained (source_at c mem) (xs := inArgument) (ys := ys) legal (seen_inside c mem)

/-- One table for each contact, valid across all source expansions exposing
    the six contacts. Arbitrary other complete reports at that contact agree
    on every occurrence/binder entry, even if they use a different script. -/
theorem binding_tables (c : Contact) (mem : c ∈ pairs) :
    ∃ table, (∀ xs u, run (initial source) ([.arg] :: xs) = some u →
      TraceBindingTables.Identifies c source ([.arg] :: xs) table) ∧
      ∀ i j, BindingChoice.binding table i j ↔ Patch.supports c.answer i j = true := by
  have recover := TraceBindingTables.identifies_iff (xs := inArgument) (source_at c mem)
  obtain ⟨table,saved,unique,decides⟩ := recover.mpr (seen_inside c mem)
  refine ⟨table,?_,fun i j => ((decides c.answer).mpr rfl i j).symm⟩
  intro xs u legal
  have obs := (history_iff _).mpr ⟨⟨u,legal⟩,xs,rfl⟩ c mem
  obtain ⟨other,h⟩ := (TraceBindingTables.identifies_iff (source_at c mem)).mpr obs
  exact (unique _ _ h.1) ▸ h

/-- The actual full frame sequence is public for any sound supplementary
    lookup. It stops at I; the same two source contractions certify the read. -/
theorem completed (sound : SourceWindowExtension.Sound q) (v : PublicPrefixReplay.Observers) (rem : Paired) :
    frames.length = 27 ∧ Trace (RefFire (SourceWindowExtension.reference q v rem)) frames
      (refInit placement source) terminalState ∧
    Terminal (RefStep (SourceWindowExtension.reference q v rem)) terminalState ∧
    AmbientResultCertificate.verify terminalState 0 (inArgument ++ [[]]) = some ReferenceExamples.idTerm := by
  refine ⟨by decide +kernel,TraceSourceJoin.replay_of_observations sound closed (.nil (s := refInit placement source))
    path (fun c mem => ⟨_,seen_inside c mem⟩) rem,?_,?_⟩
  · exact (ReferenceCertificate.stopped_iff _ _).mp (by decide +kernel)
  · exact AmbientResultCertificate.verify_of_read closed path.steps
      ((ReferenceCertificate.stopped_iff _ _).mp (by decide +kernel))
      (by decide +kernel) (moves := inArgument ++ [[]]) (u := erased) rfl rfl rfl

end S8S10.PortOrigin.ErasedOmegaTraceRead
