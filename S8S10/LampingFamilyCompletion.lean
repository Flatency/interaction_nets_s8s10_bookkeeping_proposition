import S8S10.LampingCurrentFamily
import Lamping.Lambda.CompleteFamilyRounds

namespace S8S10.PortOrigin.LampingFamilyCompletion

open Lamping Lambda
open LampingProjection (familyAt_spec developSelection whole_of_familyAt)

/-- Whole-family rounds following a fixed history. Family membership for each
    new round is evaluated with the original history still attached. -/
inductive RoundsFrom (pre : ParallelHistory src mid) : {dst : Lambda.Term} → ParallelHistory mid dst → Prop where
  | nil : RoundsFrom pre (.nil mid)
  | step {tail : ParallelHistory mid t} {h : ParallelStep ps t u} :
      RoundsFrom pre tail → CompleteFamilyStep (pre.append tail) h →
      RoundsFrom pre (tail.append (.single h))

theorem RoundsFrom.complete {pre : ParallelHistory src mid} {tail : ParallelHistory mid dst}
    (rounds : RoundsFrom pre tail) (complete : CompleteDerivation pre) :
    CompleteDerivation (pre.append tail) := by
  induction rounds with
  | nil => simpa only [ParallelHistory.append_nil] using complete
  | step _ whole ih => rw [← ParallelHistory.append_assoc]; exact .step ih whole

/-- Put the first whole-family round back in front of its continuation. -/
private theorem cons_round {pre : ParallelHistory src mid} {h : ParallelStep ps mid t}
    {tail : ParallelHistory t dst} (whole : CompleteFamilyStep pre h)
    (rounds : RoundsFrom (pre.append (.single h)) tail) :
    RoundsFrom pre ((ParallelHistory.single h).append tail) := by
  induction rounds with
  | nil =>
    rw [ParallelHistory.append_nil]
    exact RoundsFrom.step (tail := .nil mid) .nil (by simpa only [ParallelHistory.append_nil] using whole)
  | step _ last ih =>
    rw [← ParallelHistory.append_assoc]
    exact .step ih (by simpa only [ParallelHistory.append_assoc] using last)

/-- Append a whole family chosen at the current term. The upstream round
    list records the same family even if its first representative is another copy. -/
private theorem take_family (pre : ParallelHistory src mid) (r : RedexOcc mid) :
    ∃ dst ps, ∃ h : ParallelStep ps mid dst, CompleteFamilyStep pre h ∧
      roundFamilySupport (pre.append (.single h)) =
        roundFamilySupport pre ++ [familyClassOf ⟨mid,pre,r⟩] := by
  obtain ⟨ps,found,_,same⟩ := familyAt_spec pre r
  let h := developSelection ps mid
  have whole := whole_of_familyAt pre r found h
  obtain ⟨q,first⟩ := whole.firstSelectedRedex_some
  have eq := (familyClassOf_eq_iff _ _).mpr ((same q).mp (firstSelectedRedex_selected _ _ q first))
  exact ⟨_,ps,h,whole,by rw [roundFamilySupport_append,roundFamilySupportAt_single pre h q first,eq]⟩

/-- Each live requested family consumes one entry of the finite list.
    Erased requests can stay in the list when no selected redex remains. -/
private theorem exhaust (wanted left : List (FamilyClass src)) (pre : ParallelHistory src mid)
    (complete : CompleteDerivation pre) (within : roundFamilySupport pre ⊆ wanted)
    (remaining : ∀ c ∈ wanted, c ∈ left ∨ c ∈ roundFamilySupport pre) :
    ∃ dst, ∃ tail : ParallelHistory mid dst, RoundsFrom pre tail ∧
      DevelopsFamilies (pre.append tail) (fun a => familyClassOf a ∈ wanted) ∧
      tail.length ≤ left.length := by
  classical
  by_cases live : ∃ r : RedexOcc mid, familyClassOf ⟨mid,pre,r⟩ ∈ wanted
  · obtain ⟨r,requested⟩ := live
    let c := familyClassOf ⟨mid,pre,r⟩
    have fresh : c ∉ roundFamilySupport pre := by
      intro old
      have used := (complete.mem_roundFamilySupport ⟨mid,pre,r⟩).mp old
      exact complete.no_future_family (.nil _) r (by simpa only [ParallelHistory.append_nil] using used)
    have unused : c ∈ left := (remaining c requested).resolve_right fresh
    obtain ⟨_,_,h,whole,rounds⟩ := take_family pre r
    let next := pre.append (.single h)
    have grows : roundFamilySupport next = roundFamilySupport pre ++ [c] := rounds
    have nextWithin : roundFamilySupport next ⊆ wanted := by
      rw [grows]
      intro a mem
      rcases List.mem_append.mp mem with old | last
      · exact within old
      · exact List.mem_singleton.mp last ▸ requested
    have todo (a) (ha : a ∈ wanted) : a ∈ left.erase c ∨ a ∈ roundFamilySupport next := by
      rw [grows,List.mem_append,List.mem_singleton]
      by_cases eq : a = c
      · exact .inr (.inr eq)
      · exact (remaining a ha).elim (fun h => .inl ((List.mem_erase_of_ne eq).mpr h)) (fun h => .inr (.inl h))
    obtain ⟨dst,tail,ok,dev,bound⟩ := exhaust wanted (left.erase c) next (.step complete whole) nextWithin todo
    refine ⟨dst,(ParallelHistory.single h).append tail,cons_round whole ok,?_,?_⟩
    · simpa only [next,ParallelHistory.append_assoc] using dev
    · rw [ParallelHistory.length_append]
      change 1 + tail.length ≤ left.length
      rw [List.length_erase_of_mem unused] at bound
      have pos := List.length_pos_of_mem unused
      omega
  · refine ⟨mid,.nil mid,.nil,?_,Nat.zero_le _⟩
    rw [ParallelHistory.append_nil]
    exact ⟨fun a used => within ((complete.mem_roundFamilySupport a).mpr used),
      fun r present => live ⟨r,present⟩⟩
termination_by left.length
decreasing_by
  classical
  rw [List.length_erase_of_mem unused]
  have pos := List.length_pos_of_mem unused
  omega

/-- Extend the given complete history literally. Only new rounds are charged
    to the requested list. The same extension covers every history supported
    on the old and requested families, up to permutation after extension. -/
theorem extend_cover (pre : ParallelHistory src mid) (complete : CompleteDerivation pre)
    (wanted : List (FamilyClass src)) :
    ∃ dst, ∃ tail : ParallelHistory mid dst, RoundsFrom pre tail ∧ tail.length ≤ wanted.length ∧
      DevelopsFamilies (pre.append tail) (fun a => familyClassOf a ∈ roundFamilySupport pre ++ wanted) ∧
      ∀ {z} (request : ParallelHistory src z), familySupport request ⊆ roundFamilySupport pre ++ wanted →
        HistoryPrefix request (pre.append tail) := by
  obtain ⟨dst,tail,rounds,dev,bound⟩ := exhaust (roundFamilySupport pre ++ wanted) wanted pre complete
    (fun _ mem => List.mem_append.mpr (.inl mem)) (fun _ mem => (List.mem_append.mp mem).symm)
  exact ⟨dst,tail,rounds,bound,dev,fun req sub =>
    RelativeFamilies.prefix_development (fun a used => sub ((mem_familySupport req a).mpr used)) dev⟩

/-- One finite complete history covers *all* finite histories using only
    the specified families, modulo genuine permutation after extension.
    No normal form or prior family schedule is required. -/
theorem finite_cover (families : List (FamilyClass src)) :
    ∃ dst, ∃ whole : ParallelHistory src dst, CompleteDerivation whole ∧ whole.length ≤ families.length ∧
      DevelopsFamilies whole (fun a => familyClassOf a ∈ families) ∧
      ∀ {mid} (pre : ParallelHistory src mid), familySupport pre ⊆ families → HistoryPrefix pre whole := by
  obtain ⟨dst,whole,rounds,bound,dev,cover⟩ := extend_cover (.nil src) (.nil _) families
  exact ⟨dst,whole,rounds.complete (.nil _),bound,dev,cover⟩

end S8S10.PortOrigin.LampingFamilyCompletion
