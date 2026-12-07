import S8S10.GuardedStack

namespace S8S10.PortOrigin.GuardedStack

/-- Restrict a witnessed path to inputs whose known prefix is `entry`. -/
def restrict (entry : List Bool) (p : Option PrefixMap) : Option PrefixMap :=
  compose (some ⟨entry,entry⟩) p

theorem restrict_spec (entry : List Bool) (p : Option PrefixMap) (s t : List Bool) :
    Denotes (restrict entry p) s t ↔ (∃ tail, s = entry ++ tail) ∧ Denotes p s t := by
  rw [restrict,compose_spec]
  constructor
  · rintro ⟨_,⟨_,h,tail,atEntry,out⟩,next⟩
    cases h
    exact ⟨⟨tail,atEntry⟩, (out.trans atEntry.symm) ▸ next⟩
  · rintro ⟨⟨tail,h⟩,next⟩
    exact ⟨s,⟨_,rfl,tail,h,h⟩,next⟩

/-- A finite check for whether every admitted output has the given head.
An empty domain accepts the universal condition vacuously. -/
def ForcesHead (p : Option PrefixMap) (b : Bool) : Prop :=
  match p with
  | none => True
  | some m => m.put.head? = some b

instance (p : Option PrefixMap) (b : Bool) : Decidable (ForcesHead p b) := by
  cases p <;> unfold ForcesHead <;> infer_instance

theorem forcesHead_spec (p : Option PrefixMap) (b : Bool) :
    ForcesHead p b ↔ ∀ s t, Denotes p s t → t.head? = some b := by
  cases p with
  | none =>
    constructor
    · rintro _ _ _ ⟨_,eq,_⟩
      cases eq
    · intro _
      trivial
  | some m =>
    constructor
    · rintro h _ _ ⟨_,eq,tail,_,rfl⟩
      cases eq
      change m.put.head? = some b at h
      cases put : m.put with
      | nil => simp [put] at h
      | cons a rest => simpa [put] using h
    · intro h
      exact h m.take m.put ⟨m,rfl,[],by simp,by simp⟩

/-- When the finite head check fails, the shortest admissible input
already displays the abstract failure, without needing to test tails. -/
theorem shortest_failure (h : ¬ ForcesHead (some m) b) :
    Denotes (some m) m.take m.put ∧ m.put.head? ≠ some b ∧
      ∀ s t, Denotes (some m) s t → m.take.length ≤ s.length := by
  refine ⟨⟨m,rfl,[],by simp,by simp⟩,h,?_⟩
  rintro _ _ ⟨_,eq,tail,rfl,_⟩
  cases eq
  simp

/-- The new itinerary may admit additional contexts. Inclusion of the
old partial map forces the same suffix extension on both borders. -/
theorem included_iff (old new : PrefixMap) :
    (∀ s t, Denotes (some old) s t → Denotes (some new) s t) ↔
      ∃ d, old.take = new.take ++ d ∧ old.put = new.put ++ d := by
  constructor
  · intro h
    obtain ⟨_,eq,d,x,y⟩ := h old.take old.put ⟨old,rfl,[],by simp,by simp⟩
    cases eq
    exact ⟨d,x,y⟩
  · rintro ⟨d,x,y⟩ s t ⟨_,eq,tail,inp,out⟩
    cases eq
    exact ⟨new,rfl,d++tail,
      by simpa only [x,List.append_assoc] using inp,
      by simpa only [y,List.append_assoc] using out⟩

theorem head_restored_with_extra (b : Bool) :
    summarize [.pop b,.push (!b),.push b] = some ⟨[b],[b,!b]⟩ ∧
      ForcesHead (summarize [.pop b,.push (!b),.push b]) b := ⟨rfl,rfl⟩

end S8S10.PortOrigin.GuardedStack
