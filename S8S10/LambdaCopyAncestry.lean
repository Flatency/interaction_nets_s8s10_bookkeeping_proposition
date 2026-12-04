import S8S10.Machine

namespace S8S10.PortOrigin.LambdaCopyAncestry

variable {id : Nat}

/-- A resident address is distinct from both principals of this event. -/
def Away (id : Nat) (f : Frame) : Prop := id ≠ f.positiveId ∧ id ≠ f.negativeId

instance (id : Nat) (f : Frame) : Decidable (Away id f) := by unfold Away; infer_instance

private def clean (id : Nat) (past : List Frame) : Bool :=
  past.all fun f => decide (Away id f)

private theorem clean_iff : clean id past = true ↔ ∀ f ∈ past, Away id f := by
  simp [clean, List.all_eq_true]

private def output? (base id : Nat) : Option Bool :=
  if id = base then some false else if id = base + 1 then some true else none

private theorem output_iff : output? base id = some b ↔ id = base + b.toNat := by
  by_cases left : id = base <;> by_cases right : id = base + 1 <;>
    cases b <;> simp_all [output?]

/-- Recover an original address and the chronological fork/branch choices of
    its copied lambdas. The empty history returns the queried address; its tag
    is supplied by the live query or by the oldest selected spread. -/
def spine (id : Nat) : List Frame → Option (Nat × List (Nat × Bool))
  | [] => some (id, [])
  | f :: past =>
    if id < f.before.nextId then
      if (id, Tag.lam) ∈ f.before.nodes ∧ Away id f then spine id past else none
    else if f.action.positive = .lam ∧ f.action.negative = .dupNeg ∧ clean f.negativeId past then do
      let b ← output? f.before.nextId id
      let (root, choices) ← spine f.positiveId past
      return (root, choices ++ [(f.negativeId, b)])
    else none

/-- Each constructor accounts for one recorded frame. Only a spread extends
    the branch path, and only its two lambda outputs have such a derivation. -/
inductive Ancestry : List Frame → Nat → Nat → List (Nat × Bool) → Prop where
  | initial {id : Nat} : Ancestry [] id id []
  | retain {id : Nat} (live : (id, Tag.lam) ∈ f.before.nodes) (away : Away id f)
      (parent : Ancestry past id root choices) : Ancestry (f :: past) id root choices
  | spread (lam : f.action.positive = .lam) (fork : f.action.negative = .dupNeg)
      (original : ∀ e ∈ past, Away f.negativeId e) (b : Bool)
      (parent : Ancestry past f.positiveId root choices) :
      Ancestry (f :: past) (f.before.nextId + b.toNat) root (choices ++ [(f.negativeId, b)])

theorem Ancestry.complete (a : Ancestry past id root choices) :
    spine id past = some (root, choices) := by
  induction a with
  | initial => rfl
  | retain live away _ ih =>
    simpa only [spine, if_pos (Net.lt_nextId_of_mem live), if_pos (And.intro live away)] using ih
  | @spread past bRoot bs f lam fork original b _ ih =>
    have fresh : ¬ f.before.nextId + b.toNat < f.before.nextId := by omega
    simp [spine, fresh, lam, fork, clean_iff.mpr original, output_iff.mpr rfl, ih]

theorem spine_iff : spine id past = some (root, choices) ↔ Ancestry past id root choices := by
  refine ⟨?_, Ancestry.complete⟩
  induction past generalizing id root choices with
  | nil =>
    intro found
    cases found
    exact .initial
  | cons f past ih =>
    intro found
    unfold spine at found
    split at found
    · split at found
      · rename_i resident
        exact .retain resident.1 resident.2 (ih found)
      · contradiction
    · split at found
      · rename_i birth
        obtain ⟨b, slot, found⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨⟨r, cs⟩, prior, eq⟩ := Option.bind_eq_some_iff.mp found
        cases eq
        rw [output_iff.mp slot]
        exact .spread birth.1 birth.2.1 (clean_iff.mp birth.2.2) b (ih prior)
      · contradiction

/-- The actual physical output in each branch of a native lambda spread. -/
theorem spread_live (edge : RefFire o s f u) (lam : f.action.positive = .lam)
    (fork : f.action.negative = .dupNeg) (b : Bool) :
    (f.before.nextId + b.toNat, Tag.lam) ∈ u.net.nodes := by
  cases edge with
  | @fire i j a t rhs active patch =>
    change a = .lam at lam
    change t = .dupNeg at fork
    subst a; subst t
    have selected (bit : Bool) : nativeRhs bit .lam .dupNeg =
        some ((nativeRhs false .lam .dupNeg).getD default) := by cases bit <;> rfl
    cases Option.some.inj (patch.symm.trans (selected _))
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨(b.toNat, Tag.lam), ?_, rfl⟩
    cases b <;> decide

theorem at_spread (edge : RefFire o s f u) (lam : f.action.positive = .lam)
    (fork : f.action.negative = .dupNeg) (original : ∀ e ∈ s.past, Away f.negativeId e)
    (parent : spine f.positiveId s.past = some (root, choices)) (b : Bool) :
    spine (f.before.nextId + b.toNat) u.past = some (root, choices ++ [(f.negativeId, b)]) := by
  have hist : u.past = f :: s.past := by cases edge; rfl
  rw [hist]
  exact (Ancestry.spread lam fork original b (spine_iff.mp parent)).complete

theorem waits (delay : Schedule.Trace (RefFire o) fs s u)
    (live : (id, Tag.lam) ∈ s.net.nodes) (away : ∀ f ∈ fs, Away id f) :
    spine id u.past = spine id s.past := by
  induction delay with
  | nil => rfl
  | @cons s f mid fs u edge tail ih =>
    have apart := away f (.head _)
    cases edge with
    | fire active patch =>
      rw [ih (contract_retains_node live apart.1 apart.2) (fun e he => away e (.tail _ he))]
      exact if_pos_of_resident live apart
where
  if_pos_of_resident {f : Frame} {past : List Frame} (live : (id, Tag.lam) ∈ f.before.nodes)
      (away : Away id f) : spine id (f :: past) = spine id past := by
    simp [spine, Net.lt_nextId_of_mem live, live, away]

/-- An ancestry through a specified native schedule, indexed by its complete
    chronological frame list. A spread changes the followed address to the
    selected newborn. Every other firing retains the same physical cell. -/
inductive NativeAncestry (o : Oracle) (start : RefState) :
    List Frame → RefState → Nat → Nat → List (Nat × Bool) → Prop where
  | initial {id : Nat} (live : (id, Tag.lam) ∈ start.net.nodes) :
      NativeAncestry o start [] start id id []
  | retain {id : Nat} (prior : NativeAncestry o start fs s id root choices)
      (edge : RefFire o s f u) (apart : Away id f) :
      NativeAncestry o start (fs ++ [f]) u id root choices
  | spread (prior : NativeAncestry o start fs s f.positiveId root choices)
      (edge : RefFire o s f u) (lam : f.action.positive = .lam)
      (fork : f.action.negative = .dupNeg) (original : ∀ e ∈ s.past, Away f.negativeId e)
      (b : Bool) :
      NativeAncestry o start (fs ++ [f]) u (f.before.nextId + b.toNat) root
        (choices ++ [(f.negativeId, b)])

theorem NativeAncestry.root_live (a : NativeAncestry o start fs s id root choices) :
    (root, Tag.lam) ∈ start.net.nodes := by
  induction a <;> assumption

theorem NativeAncestry.live (a : NativeAncestry o start fs s id root choices) :
    (id, Tag.lam) ∈ s.net.nodes := by
  induction a with
  | initial h => exact h
  | retain prior edge apart ih =>
    cases edge
    exact contract_retains_node ih apart.1 apart.2
  | spread prior edge lam fork clean b _ => exact spread_live edge lam fork b

theorem NativeAncestry.read (a : NativeAncestry o start fs s id root choices)
    (empty : start.past = []) : spine id s.past = some (root, choices) := by
  induction a with
  | initial => simp [empty, spine]
  | retain prior edge apart ih =>
    have delay := Schedule.Trace.cons edge Schedule.Trace.nil
    exact (waits delay prior.live (fun e mem => (List.mem_singleton.mp mem) ▸ apart)).trans ih
  | spread prior edge lam fork orig b ih => exact at_spread edge lam fork orig ih b

private def Covered (o : Oracle) (start : RefState) (fs : List Frame) (s : RefState) : Prop :=
  ∀ id root choices, (id, Tag.lam) ∈ s.net.nodes → spine id s.past = some (root, choices) →
    NativeAncestry o start fs s id root choices

private theorem cover_step (pre : Covered o start fs s) (edge : RefFire o s f u) :
    Covered o start (fs ++ [f]) u := by
  intro id root choices _ found
  have hist : u.past = f :: s.past := by cases edge; rfl
  have before : f.before = s.net := by cases edge; rfl
  rw [hist, spine_iff] at found
  cases found with
  | retain live apart prior =>
    exact .retain (pre _ _ _ (before ▸ live) prior.complete) edge apart
  | spread lam fork orig b prior =>
    have input : (f.positiveId, Tag.lam) ∈ s.net.nodes := by
      cases edge with
      | fire active patch => exact lam ▸ active.2.1
    exact .spread (pre _ _ _ input prior.complete) edge lam fork orig b

private theorem cover_trace (run : Schedule.Trace (RefFire o) gs s u) (pre : Covered o start fs s) :
    Covered o start (fs ++ gs) u := by
  induction run generalizing fs with
  | nil => simpa using pre
  | cons edge tail ih => simpa using ih (cover_step pre edge)

/-- For every live lambda reached from an empty history, the executable answer
    exists exactly when these same native frames carry the corresponding
    original lambda through the indicated sequence of branch outputs. -/
theorem native_iff (run : Schedule.Trace (RefFire o) fs start s) (empty : start.past = [])
    (live : (id, Tag.lam) ∈ s.net.nodes) :
    spine id s.past = some (root, choices) ↔ NativeAncestry o start fs s id root choices := by
  refine ⟨?_, fun a => a.read empty⟩
  have initial : Covered o start [] start := by
    intro n root choices mem hit
    rw [empty] at hit
    cases hit
    exact .initial mem
  exact (cover_trace run initial) _ _ _ live

end S8S10.PortOrigin.LambdaCopyAncestry
