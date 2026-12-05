import S8S10.NativeLamFanWord

/-! A surviving head reached from an empty request stack has an observed
push origin. The suffix after that push balances independently of the stack. -/
namespace S8S10.PortOrigin.NativeLamSurvivingPush

open NativeLamFanEvents (Event applyEvent)
open NativeLamFanWord (run Balanced)

private theorem provenance_aux (size : Nat) :
    ∀ (word : List Event), word.length = size →
      ∀ (bit : Bool) (tail : List Bool), run word [] = some (bit :: tail) →
        ∃ before after, word = before ++ (.push bit :: after) ∧
          run before [] = some tail ∧ Balanced after := by
  induction size using Nat.strongRecOn with
  | ind size ih =>
    intro word length bit tail hit
    rcases List.eq_nil_or_concat word with empty | ⟨prior,event,split⟩
    · subst word
      simp [run] at hit
    · subst word
      simp only [List.concat_eq_append] at length hit ⊢
      have shorter : prior.length < size := by
        simp only [List.length_append,List.length_singleton] at length
        omega
      rw [NativeLamFanWord.run_append] at hit
      obtain ⟨middle,first,last⟩ := Option.bind_eq_some_iff.mp hit
      cases event with
      | idle =>
        have same : middle = bit :: tail := by simpa [run,applyEvent] using last
        subst middle
        obtain ⟨before,after,split,origin,safe⟩ :=
          ih prior.length shorter prior rfl bit tail first
        refine ⟨before,after ++ [.idle],?_,origin,?_⟩
        · simp only [split,List.append_assoc,List.cons_append]
        · exact safe.append (Balanced.idle Balanced.nil)
      | push pushed =>
        have same : pushed :: middle = bit :: tail := by simpa [run,applyEvent] using last
        obtain ⟨rfl,rfl⟩ := List.cons.inj same
        exact ⟨prior,[],rfl,first,Balanced.nil⟩
      | pop =>
        cases middle with
        | nil => simp [run,applyEvent] at last
        | cons top rest =>
          have same : rest = bit :: tail := by simpa [run,applyEvent] using last
          subst rest
          obtain ⟨beforeTop,afterTop,topSplit,topOrigin,topSafe⟩ :=
            ih prior.length shorter prior rfl top (bit :: tail) first
          have beforeShorter : beforeTop.length < size := by
            have lengths := congrArg List.length topSplit
            simp only [List.length_append,List.length_cons] at lengths
            omega
          obtain ⟨before,after,split,origin,safe⟩ :=
            ih beforeTop.length beforeShorter beforeTop rfl bit tail topOrigin
          refine ⟨before,after ++ (.push top :: (afterTop ++ [.pop])),?_,origin,?_⟩
          · simp only [topSplit,split,List.append_assoc,List.cons_append]
          · exact safe.append (topSafe.wrap top)

/-- From an empty stack, the final head is an actual push in the word.
Everything after its surviving occurrence is a depth-balanced word; the
prior before that push already produces exactly the final older tail. -/
theorem of_empty (hit : run word [] = some (bit :: tail)) :
    ∃ before after, word = before ++ (.push bit :: after) ∧
      run before [] = some tail ∧ Balanced after :=
  provenance_aux word.length word rfl bit tail hit

#print axioms of_empty
end S8S10.PortOrigin.NativeLamSurvivingPush
