import S8S10.CheckpointCopyWords
import S8S10.RepeatedPortDescendants

namespace S8S10.PortOrigin.RepeatedCopySiteCoverage

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (run initial step redexAddresses)
open RepeatedRecognition (callKey sourceKey Exposes)
open RepeatedSource (afterOuter)
open CheckpointCopySites (fromNative cuts operands)

/-- Replay the same source cut in two markings. At exhaustion a live
    frontier is always rejected, even if the other marking cannot step. -/
private def check (ok : Marked → Marked → Bool) : Nat → Marked → Marked → Bool
  | 0,s,image => ok s image && (redexAddresses s).isEmpty
  | n+1,s,image => ok s image && (redexAddresses s).all fun p =>
      match step s p, step image p with
      | some u,some v => check ok n u v
      | _,_ => false

private theorem sound {n} (pass : check ok n s image = true) (ran : run s xs = some u)
    (go : run image xs = some v) : ok u v = true := by
  induction n generalizing xs s image with
  | zero =>
    obtain ⟨here,empty⟩ := Bool.and_eq_true_iff.mp pass
    cases xs with
    | nil => cases ran; cases go; exact here
    | cons p rest =>
      obtain ⟨z,fired,_⟩ := Option.bind_eq_some_iff.mp ran
      obtain mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,fired⟩
      rw [List.isEmpty_iff.mp empty] at mem
      contradiction
  | succ n ih =>
    obtain ⟨here,more⟩ := Bool.and_eq_true_iff.mp pass
    cases xs with
    | nil => cases ran; cases go; exact here
    | cons p rest =>
      obtain ⟨z,fired,tail⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨w,other,rest_⟩ := Option.bind_eq_some_iff.mp go
      have atP := List.all_eq_true.mp more p (FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,fired⟩)
      simp only [fired,other] at atP
      exact ih atP tail rest_

/-- Compare only the two input operands of current betas. There is no
    test on any output port or on the choice made at an interaction. -/
private def agrees (s image : Marked) :=
  (redexAddresses s).all fun p => [false,true].all fun i =>
    (operands afterOuter image p == some (callKey i)) == (sourceKey s p == some (callKey i))

private theorem certificate : check agrees 6 afterOuter (initial afterOuter.erase) = true := by decide +kernel

/-- After the two callers split, the descendant search finds *all and only*
    the betas of that dynamic call in any finite source schedule. This also
    covers schedules reducing the inner beta before entering its caller. -/
theorem complete (site : Exposes r p n i) (path : run afterOuter xs = some s) :
    ∃ ps, fromNative afterOuter xs r p n = some ps ∧ ∀ c, c ∈ ps ↔
      (∃ u, step s c = some u) ∧ sourceKey s c = some (callKey i) := by
  obtain ⟨image,go,_⟩ := CheckpointPortDescendants.replay path
  obtain ⟨ps,got⟩ := Option.isSome_iff_exists.mp (show (cuts afterOuter xs (callKey i)).isSome by simp [cuts,go])
  refine ⟨ps,by simpa [fromNative,site.2] using got,fun c => ?_⟩
  have good := sound certificate path go
  rw [CheckpointCopySites.cuts_iff path got]
  apply and_congr_right
  intro fires
  have atC := List.all_eq_true.mp good c (FiniteSourceHistory.mem_redexAddresses.mpr fires)
  have both := beq_iff_eq.mp (List.all_eq_true.mp atC i (by cases i <;> simp))
  have eq : operands afterOuter image c = some (callKey i) ↔ sourceKey s c = some (callKey i) := by
    simpa [beq_iff_eq] using congrArg (· = true) both |> Iff.of_eq
  rw [← eq]
  cases key_ : callKey i with | mk obj lam =>
    cases va : LampingResidualOrigins.parent afterOuter image (c ++ [.arg]) <;>
      cases la : LampingResidualOrigins.parent afterOuter image (c ++ [.fn]) <;>
      simp [CheckpointPortDescendants.ancestor,operands,go,va,la,bind,Option.bind]

/-- A successful search can enter the already verified four-port source
    semantics directly. No four-port table or equality of schedules is input. -/
theorem matched_binding (site : Exposes r p n i) (path : run afterOuter xs = some s)
    (found : fromNative afterOuter xs r p n = some ps) (atC : c ∈ ps) (j : Bool) :
    ∃ u, step s c = some u ∧ VariablePortReference.owner u (RepeatedPortDescendants.leaf i j) =
      some (RepeatedPortDescendants.lam i j) := by
  obtain ⟨qs,read,spec⟩ := complete site path
  cases Option.some.inj (read.symm.trans found)
  obtain ⟨⟨u,fire⟩,key⟩ := (spec c).mp atC
  have start : run RepeatedSource.initial ([] :: xs) = some s := by
    change (some afterOuter).bind (fun z => run z xs) = some s
    exact path
  exact ⟨u,fire,RepeatedPortDescendants.copy_binding start key fire j⟩

def survives (s : Marked) (ys : List Addr) (z : Marked) (i j : Bool) :=
  ∃ v b, Source.binderAt z.erase v = some b ∧ CheckpointPortDescendants.ancestor s ys v =
    some (RepeatedPortDescendants.leaf i j)

/-- Start with native producers, search for their source beta, cross it, then
    read its surviving descendants. The selection bit is a conclusion. If a
    whole arm disappears this later observation licenses neither patch. -/
theorem choice (nativePrefix : Schedule.Steps (RefStep o) k RepeatedTrace.initial r) (site : Exposes r p n i) (path : run afterOuter xs = some s)
    (found : fromNative afterOuter xs r p n = some ps) (atC : c ∈ ps)
    (fire : step s c = some u) (tail : run u ys = some z) (d : Bool) :
    BindingChoice.select (RepeatedPortDescendants.read u ys r r p n) = some d ↔
      d = true ∧ ∀ j, survives u ys z i j := by
  obtain ⟨qs,names,all_⟩ := complete site path
  cases Option.some.inj (names.symm.trans found)
  obtain ⟨_,key⟩ := (all_ c).mp atC
  have start : run RepeatedSource.initial ([] :: xs) = some s := path
  let cells := RepeatedPortDescendants.read u ys r r p n
  -- Exposure as a live pair is independent of allocation. The producer proof
  -- also needs the genuine reference prefix leading to this state.
  have occ (a b : Bool) :
      (cells a b).isSome = true ∧ (BindingChoice.binding cells a b ↔ a = b ∧ survives u ys z i b) := by
    obtain ⟨rows,read_,mem⟩ := RepeatedPortDescendants.physical nativePrefix site nativePrefix site start key fire tail a b
    change cells a b = some rows at read_
    refine ⟨by simp [read_],?_⟩
    simp only [BindingChoice.binding,read_,Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
    constructor
    · rintro ⟨⟨v,l⟩,inside⟩
      obtain ⟨bind,var,_,same⟩ := (mem v l).mp inside
      exact ⟨same,v,l,bind,var⟩
    · rintro ⟨same,v,l,bind,var⟩
      exact ⟨(v,l),(mem v l).mpr ⟨bind,var,rfl,same⟩⟩
  change BindingChoice.select cells = some d ↔ _
  constructor
  · intro h
    have fits := (((BindingChoice.select_eq_some_iff cells d).mp h).2 d).mpr rfl
    have yes : d = true := by
      cases d with
      | true => rfl
      | false =>
        have off := ((occ false true).2.mp ((fits false true).mp (by decide))).1
        contradiction
    refine ⟨yes,fun j => ?_⟩
    exact ((occ j j).2.mp ((fits j j).mp (by simp [yes,Patch.supports_ann]))).2
  · rintro ⟨rfl,live⟩
    apply BindingChoice.select_by_occupancy true (fun a b => (occ a b).1)
    intro a b
    simp [(occ a b).2,live,Patch.supports_ann]

theorem ann_at_copy (nativePrefix : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (site : Exposes r p n i) (path : run afterOuter xs = some s)
    (found : fromNative afterOuter xs r p n = some ps) (atC : c ∈ ps) :
    ∃ u, step s c = some u ∧ BindingChoice.select (RepeatedPortDescendants.read u [] r r p n) = some true := by
  obtain ⟨u,fire,_⟩ := matched_binding site path found atC false
  refine ⟨u,fire,(choice nativePrefix site path found atC fire (show run u [] = some u from rfl) true).mpr ⟨rfl,?_⟩⟩
  intro j
  obtain ⟨w,same,owner⟩ := matched_binding site path found atC j
  cases Option.some.inj (fire.symm.trans same)
  have start : run RepeatedSource.initial ([] :: xs) = some s := path
  have reached : run (initial RepeatedSource.source) (([] :: xs) ++ [c]) = some u := by
    change run RepeatedSource.initial _ = some u
    rw [FiniteSourceHistory.run_append,start]
    change (step s c).bind some = some u
    rw [fire]; rfl
  obtain ⟨v,b,var,_,edge⟩ := (VariablePortReference.owner_iff reached).mp owner
  obtain ⟨body,q,split_,host,leaf⟩ := LexicalSubterm.binder_iff.mp edge
  have atV : Source.subtermAt u.erase v = some (.var (q.count .body)) := by
    rw [split_,LampingProjection.descend host]; exact leaf
  exact ⟨v,b,edge,by simp [CheckpointPortDescendants.ancestor,run,LampingResidualOrigins.parent,
    LampingResidualOrigins.initial_origin atV,var]⟩

/-- Directly usable on the two source snapshots. No list of intervening
    beta addresses is an argument to the candidate computation. -/
theorem word_ann (nativePrefix : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (site : Exposes r p n i) (path : run afterOuter xs = some s)
    (mem : c ∈ CheckpointCopyWords.cutsFromWords afterOuter s (callKey i)) :
    ∃ u, step s c = some u ∧ BindingChoice.select (RepeatedPortDescendants.read u [] r r p n) = some true := by
  have early : run (initial RepeatedSource.source) [[]] = some afterOuter := rfl
  apply ann_at_copy nativePrefix site path _ mem
  simpa [fromNative,site.2] using CheckpointCopyWords.cuts_eq (key := callKey i) early path

end S8S10.PortOrigin.RepeatedCopySiteCoverage
