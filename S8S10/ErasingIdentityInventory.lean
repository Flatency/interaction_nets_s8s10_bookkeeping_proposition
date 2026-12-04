import S8S10.ErasingIdentityPrefix

namespace S8S10.ErasingIdentityInventory

open FrozenHeadBeta (initial afterBeta base)
open ReferenceExamples (idTerm)

private abbrev after (t : Term) := (PortOrigin.ErasingIdentityPrefix.after t).net

private theorem cases_node {g rhs : Net Tag} (node : (k,t) ∈ (contract nativeSignature g i j a b rhs).nodes) :
    ((k,t) ∈ g.nodes ∧ k ≠ i ∧ k ≠ j) ∨ (k,t) ∈ rhs.nodes.map (fun x => (g.nextId + x.1,x.2)) := by
  rcases List.mem_append.mp node with old | born
  · obtain ⟨mem,ok⟩ := List.mem_filter.mp old
    exact Or.inl ⟨mem,by simpa [Bool.and_eq_true,bne_iff_ne] using
      (show (k != i && k != j) = true from ok)⟩
  · exact Or.inr born

/-- Only one of the five nodes allocated by the head rules survives (the
    new lambda). Every other resident was in the initial eraser/argument. -/
theorem nodes (node : (i,a) ∈ (after t).nodes) :
    (i = (afterBeta idTerm t).net.nextId ∧ a = .lam) ∨
    ((i,a) ∈ (initial idTerm t).net.nodes ∧ 4 ≤ i ∧ i < base idTerm t) := by
  let g := (initial idTerm t).net
  let b := base idTerm t
  let k := (afterBeta idTerm t).net.nextId
  rcases cases_node node with ⟨beforeCancel,neP,neN⟩ | fresh
  · rcases cases_node beforeCancel with ⟨beforeSpread,neI,neD⟩ | fresh
    · rcases cases_node beforeSpread with ⟨beforeBeta,neOuter,neApp⟩ | fresh
      · rcases cases_node beforeBeta with ⟨old,neL,neRoot⟩ | fresh
        · exact Or.inr ⟨old,by omega,g.lt_nextId_of_mem old⟩
        · change (i,a) ∈ [(b,.app),(b+1,.nfrcNeg)] at fresh
          change i ≠ b at neApp
          change i ≠ b+1 at neD
          simp_all
      · contradiction
    · change (i,a) ∈ [(k,.lam),(k+1,.nfrcPos),(k+2,.nfrcNeg)] at fresh
      change i ≠ k+1 at neP
      change i ≠ k+2 at neN
      exact Or.inl (by simpa [neP,neN] using fresh)
  · contradiction

/-- Once the demanded result has its own root port, the rest of the net
    can only erase. Each internal operand principal was retained opposite
    an auxiliary port; the exposed argument root faces the eraser. -/
theorem only (wf : (after t).WellFormed nativeSignature boundary)
    (root : (after t).HasWire (.pin 0) (.port (afterBeta idTerm t).net.nextId 0))
    (erase : (4,.eraNeg) ∈ (after t).nodes) (entry : (after t).HasWire (.port 4 0) (.port 5 0))
    (arg : ∀ {i a}, (i,a) ∈ (initial idTerm t).net.nodes → 5 < i → i < base idTerm t →
      ∃ j s, (after t).HasWire (.port i 0) (.port j (s+1))) :
    ErasureRegion.OnlyErasing (after t) := by
  intro i j a b live
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have wire := ReadbackSockets.mate_of_wire reg live.2.2.2.2.2
  rcases nodes live.2.1 with ⟨rfl,_⟩ | ⟨member,lo,hi⟩
  · rw [ReadbackSockets.mate_of_wire reg root.symm] at wire
    cases wire
  · by_cases first : i = 4
    · subst i
      have tag := reg.tag_eq live.2.1 erase
      subst a
      cases live.2.2.2.1
    by_cases head : i = 5
    · subst i
      rw [ReadbackSockets.mate_of_wire reg entry.symm] at wire
      have same : j = 4 := by cases wire; rfl
      subst j
      exact Or.inr (reg.tag_eq live.2.2.1 erase)
    obtain ⟨other,s,aux⟩ := arg member (by omega) hi
    rw [ReadbackSockets.mate_of_wire reg aux] at wire
    cases wire

end S8S10.ErasingIdentityInventory
