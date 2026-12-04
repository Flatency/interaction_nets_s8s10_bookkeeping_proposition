import S8S10.PortOrigin

namespace S8S10.PortOrigin.FanContext

/-- A path test assigns a branch stack to each dynamic request name.
    Only the two names of the current cut are inspected or changed. -/
abbrev Context (K : Type u) := K → List Bool

variable {K : Type u} [DecidableEq K]

def push (k : K) (bit : Bool) (s : Context K) : Context K :=
  fun l => if l = k then bit :: s l else s l

/-- Enter from the positive auxiliary i and leave at negative auxiliary j.
    The two principal endpoints must carry the same intermediate context. -/
def Across (p n : K) (i j : Bool) (s t : Context K) : Prop :=
  push p i s = push n j t

/-- Traverse the actual RHS route. A grid first leaves a stack at the
    negative copy, then enters the positive front through its auxiliary. -/
def Along (p n : K) (s t : Context K) : Patch.Route → Prop
  | .direct => s = t
  | .grid copy front => ∃ middle, s = push n copy middle ∧ t = push p front middle

def After (c : Bool) (p n : K) (i j : Bool) (s t : Context K) : Prop :=
  ∃ route ∈ Patch.routes c i j, Along p n s t route

theorem same_stack (p : K) (i j : Bool) (s t : Context K) :
    Across p p i j s t ↔ i = j ∧ s = t := by
  constructor
  · intro h
    have atKey : i :: s p = j :: t p := by simpa [push] using congrFun h p
    obtain ⟨bit, tail⟩ := List.cons.inj atKey
    refine ⟨bit, funext fun x => ?_⟩
    by_cases hx : x = p
    · simpa [hx] using tail
    · simpa [push, hx] using congrFun h x
  · rintro ⟨rfl,rfl⟩
    rfl

theorem different_stacks (different : p ≠ n) (i j : Bool) (s t : Context K) :
    Across p n i j s t ↔ Along p n s t (.grid j i) := by
  constructor
  · intro h
    have atP : i :: s p = t p := by simpa [push,different] using congrFun h p
    have atN : s n = j :: t n := by simpa [push,Ne.symm different] using congrFun h n
    let middle : Context K := fun x => if x = n then t x else s x
    refine ⟨middle, funext fun x => ?_, funext fun x => ?_⟩
    · by_cases hx : x = n <;> simp [push,middle,hx,atN]
    · by_cases hx : x = p
      · simp [hx,push,middle,different,atP]
      · by_cases hn : x = n
        · simp [push,middle,hn,Ne.symm different]
        · simpa [push,middle,hx,hn] using (congrFun h x).symm
  · rintro ⟨middle,rfl,rfl⟩
    funext x
    by_cases hp : x = p <;> by_cases hn : x = n <;> simp_all [push]

theorem after_ann (p n : K) (i j : Bool) (s t : Context K) :
    After true p n i j s t ↔ i = j ∧ s = t := by
  cases i <;> cases j <;> simp [After,Patch.routes_ann,Along]

theorem after_comm (p n : K) (i j : Bool) (s t : Context K) :
    After false p n i j s t ↔ Along p n s t (.grid j i) := by
  simp [After,Patch.routes_comm]

/-- Equality of the two boundary transfers, including both endpoint stacks. -/
def Exact (p n : K) (c : Bool) : Prop :=
  ∀ i j s t, Across p n i j s t ↔ After c p n i j s t

theorem exact_iff (p n : K) (c : Bool) : Exact p n c ↔ c = decide (p = n) := by
  let empty : Context K := fun _ => []
  by_cases eq : p = n
  · subst n
    cases c with
    | true => simp only [decide_true, iff_true]; intro i j s t; rw [same_stack,after_ann]
    | false =>
      simp only [decide_true, Bool.false_eq_true, iff_false]
      intro h
      obtain ⟨m,hm,_⟩ := (after_comm ..).mp ((h false false empty empty).mp rfl)
      have bad := congrFun hm p
      simp [empty,push] at bad
  · cases c with
    | false =>
      simp only [eq,decide_false,iff_true]
      intro i j s t
      rw [different_stacks eq,after_comm]
    | true =>
      simp only [eq,decide_false, Bool.true_eq_false, iff_false]
      intro h
      have a := (different_stacks eq false true _ _).mpr ⟨empty,rfl,rfl⟩
      exact Bool.noConfusion ((after_ann ..).mp ((h ..).mp a)).1

/-- Forgetting the endpoint stacks gives the support of the physical RHS.
    Both sides quantify over paths without requiring a normal form. -/
theorem support_iff (p n : K) (i j : Bool) :
    (∃ s t, Across p n i j s t) ↔ Patch.supports (decide (p = n)) i j = true := by
  let empty : Context K := fun _ => []
  by_cases eq : p = n
  · subst n
    simp only [decide_true,Patch.supports_ann,beq_iff_eq,same_stack]
    exact ⟨fun ⟨_,_,h,_⟩ => h, fun h => ⟨empty,empty,h,rfl⟩⟩
  · simp only [eq,decide_false,Patch.supports_comm,iff_true]
    exact ⟨_,_,(different_stacks eq i j _ _).mpr ⟨empty,rfl,rfl⟩⟩

/-- Restricting the observation is explicit. With full observation the
    off-diagonal cell (false,true) always separates the native patches. -/
def FitsOn (visible binding : Bool → Bool → Prop) (c : Bool) : Prop :=
  ∀ i j, visible i j → (Patch.supports c i j = true ↔ binding i j)

theorem both_fit_iff (visible binding : Bool → Bool → Prop) :
    FitsOn visible binding true ∧ FitsOn visible binding false ↔
      ∀ i j, visible i j → i = j ∧ binding i j := by
  constructor
  · rintro ⟨ann,comm⟩ i j seen
    have wire := (comm i j seen).mp (Patch.supports_comm i j)
    exact ⟨by simpa [Patch.supports_ann] using (ann i j seen).mpr wire,wire⟩
  · intro h
    constructor <;> intro i j seen <;> obtain ⟨rfl,wire⟩ := h i j seen <;>
      simp [Patch.supports_ann,Patch.supports_comm,wire]

theorem full_unique (h : PreservesBinding binding c) (h' : PreservesBinding binding d) : c = d := by
  have off := (h false true).trans (h' false true).symm
  cases c <;> cases d <;> simp_all [Patch.supports_ann,Patch.supports_comm]

/-- Once the possible crossings have been identified independently with
    the source cells, the stronger stack transfer and binding tests agree. -/
theorem exact_iff_preserves {p n : K}
    (cells : ∀ i j, (∃ s t, Across p n i j s t) ↔ binding i j) (c : Bool) :
    Exact p n c ↔ PreservesBinding binding c := by
  have base : PreservesBinding binding (decide (p = n)) :=
    fun i j => (support_iff p n i j).symm.trans (cells i j)
  rw [exact_iff]
  exact ⟨fun eq => eq ▸ base, fun valid => full_unique valid base⟩

end S8S10.PortOrigin.FanContext
