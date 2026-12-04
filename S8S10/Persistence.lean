import S8S10.Interaction

namespace S8S10

instance [DecidableEq α] {s : Signature α} {g : Net α} {i j a b} :
    Decidable (ActiveAt s g i j a b) := by unfold ActiveAt Net.HasWire; infer_instance

abbrev DisjointPair (i j k l : Nat) := k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j

private abbrev ends (wires : List Wire) := wires.flatMap fun (u,v) => [u,v]

private theorem member_end {ws : List Wire} {x y : Endpoint}
    (h : (x,y) ∈ ws ∨ (y,x) ∈ ws) : x ∈ ends ws := by
  rcases h with h | h
  · exact List.mem_flatMap.mpr ⟨(x,y), h, by simp⟩
  · exact List.mem_flatMap.mpr ⟨(y,x), h, by simp⟩

theorem unique_mate {ws : List Wire} {x y z : Endpoint} (wf : (ends ws).Nodup)
    (hy : (x,y) ∈ ws ∨ (y,x) ∈ ws) (hz : (x,z) ∈ ws ∨ (z,x) ∈ ws) : y = z := by
  induction ws with
  | nil => simp at hy
  | cons w ws ih =>
    rcases w with ⟨u,v⟩
    simp only [ends, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at wf
    obtain ⟨⟨hne, hu⟩, hv, tail⟩ := wf
    simp only [List.mem_cons, Prod.mk.injEq] at hy hz
    by_cases hx : x = u
    · subst x
      have none := fun y (h : (u,y) ∈ ws ∨ (y,u) ∈ ws) => hu (member_end h)
      grind
    · by_cases hxv : x = v
      · subst x
        have none := fun y (h : (v,y) ∈ ws ∨ (y,v) ∈ ws) => hv (member_end h)
        grind
      · apply ih tail <;> grind

private theorem unique_label {ns : List (Nat × α)} (nodup : (ns.map Prod.fst).Nodup)
    (hx : (i,x) ∈ ns) (hy : (i,y) ∈ ns) : x = y := by
  induction ns with
  | nil => simp at hx
  | cons head ns ih =>
    rcases head with ⟨j,t⟩
    simp only [List.map_cons, List.nodup_cons] at nodup
    simp only [List.mem_cons, Prod.mk.injEq] at hx hy
    rcases nodup with ⟨hskip, tail⟩
    by_cases h : i = j
    · subst i
      have none := fun z (hz : (j,z) ∈ ns) => hskip (List.mem_map_of_mem (f := Prod.fst) hz)
      grind
    · apply ih tail <;> grind

private theorem remove_one {ns : List (Nat × α)} (nodup : (ns.map Prod.fst).Nodup)
    (present : (i,x) ∈ ns) : (ns.filter (fun n => n.1 != i)).length + 1 = ns.length := by
  induction ns with
  | nil => simp at present
  | cons head ns ih =>
    rcases head with ⟨j,t⟩
    obtain ⟨skip, tail⟩ := List.nodup_cons.mp nodup
    by_cases h : j = i
    · subst j
      have keep : ns.filter (fun n => n.1 != i) = ns := by
        apply List.filter_eq_self.mpr
        intro n hn
        have seen : n.1 ∈ ns.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hn
        have : n.1 ≠ i := fun e => skip (e ▸ seen)
        simpa using this
      simp [keep]
    · have mem : (i,x) ∈ ns := (List.mem_cons.mp present).resolve_left (by grind)
      simpa [List.filter_cons, h] using congrArg Nat.succ (ih tail mem)

/-- The physical live-node change is exactly the number of allocated RHS cells less the
two contracted cells. This counts every new cell, even if it is erased by the next step. -/
theorem contract_node_balance {s : Signature α} {g rhs : Net α} {boundary}
    (wf : g.WellFormed s boundary) (active : ActiveAt s g i j a b) :
    (contract s g i j a b rhs).nodes.length + 2 = g.nodes.length + rhs.nodes.length := by
  simp only [Net.WellFormed, Net.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at wf
  have ids := wf.1.1.1
  obtain ⟨ne, aMem, bMem, _⟩ := active
  have first := remove_one ids bMem
  let kept := g.nodes.filter (fun n => n.1 != j)
  have unique : (kept.map Prod.fst).Nodup := (List.filter_sublist.map Prod.fst).nodup ids
  have still : (i,a) ∈ kept := List.mem_filter.mpr ⟨aMem, by simp [ne]⟩
  have second := remove_one unique still
  simp only [kept, List.filter_filter] at second
  rw [contract_size]
  omega

/-- In a well-formed net every oriented principal pair is either identical or node-disjoint. -/
theorem ActiveAt.eq_or_disjoint {s : Signature α} {g : Net α} {boundary}
    (wf : g.WellFormed s boundary) (ab : ActiveAt s g i j a b) (cd : ActiveAt s g k l c d) :
    (i = k ∧ j = l ∧ a = c ∧ b = d) ∨ DisjointPair i j k l := by
  simp only [Net.WellFormed, Net.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at wf
  obtain ⟨⟨⟨nodes, wires⟩, _⟩, _⟩ := wf
  obtain ⟨ij, ha, hb, pa, pb, wab⟩ := ab
  obtain ⟨kl, hc, hd, pc, pd, wcd⟩ := cd
  change (_,_ ) ∈ g.wires ∨ (_,_) ∈ g.wires at wab wcd
  have kj : k ≠ j := by
    rintro rfl
    rw [unique_label nodes hc hb] at pc
    simp [pc] at pb
  have li : l ≠ i := by
    rintro rfl
    rw [unique_label nodes hd ha] at pd
    simp [pd] at pa
  by_cases ik : i = k
  · subst k
    have jl : j = l := (Endpoint.port.inj (unique_mate wires wab wcd)).1
    subst l
    exact .inl ⟨rfl, rfl, unique_label nodes ha hc, unique_label nodes hb hd⟩
  · right
    refine ⟨Ne.symm ik, kj, li, ?_⟩
    rintro rfl
    exact ik (Endpoint.port.inj (unique_mate wires wab.symm wcd.symm)).1

/-- Even a candidate whose auxiliaries are wired into the other pair keeps its original
principal connection and labels. Only the four node identities must be disjoint. -/
theorem ActiveAt.after_disjoint {s : Signature α} {g rhs : Net α}
    {i j k l : Nat} {a b c d : α} (active : ActiveAt s g k l c d)
    (apart : DisjointPair i j k l) : ActiveAt s (contract s g i j a b rhs) k l c d := by
  obtain ⟨ne, ck, dl, pos, neg, wire⟩ := active
  obtain ⟨ki, kj, li, lj⟩ := apart
  refine ⟨ne, contract_retains_node ck ki kj, contract_retains_node dl li lj, pos, neg, ?_⟩
  rcases wire with w | w
  · exact Or.inl (contract_retains_wire w ⟨ki,kj⟩ ⟨li,lj⟩)
  · exact Or.inr (contract_retains_wire w ⟨li,lj⟩ ⟨ki,kj⟩)

theorem fire_after_disjoint {s : Signature α} {t : RuleTable α} {g r u : Net α}
    {i j k l : Nat} {a b c d : α}
    (active : ActiveAt s g k l c d) (apart : DisjointPair i j k l)
    (selected : t c d = some u) (typed : ValidRHS s c d u) :
    let h := contract s g i j a b r
    LocalStep s t h (contract s h k l c d u) :=
  .fire (active.after_disjoint apart) selected typed

/-- A local fork at a well-formed graph either chose the same output, or each branch
can immediately fire the other's residual. This does not identify the two doubly
contracted representatives, whose allocation order can differ. -/
theorem LocalStep.equal_or_residuals {s : Signature α} {t : RuleTable α}
    {g h₁ h₂ : Net α} {boundary} (wf : g.WellFormed s boundary)
    (first : LocalStep s t g h₁) (second : LocalStep s t g h₂) :
    h₁ = h₂ ∨ ∃ v₁ v₂, LocalStep s t h₁ v₁ ∧ LocalStep s t h₂ v₂ := by
  cases first with
  | fire active₁ choice₁ typed₁ =>
    cases second with
    | fire active₂ choice₂ typed₂ =>
      rcases active₁.eq_or_disjoint wf active₂ with ⟨rfl,rfl,rfl,rfl⟩ | apart
      · obtain rfl := table_context_independent choice₁ choice₂
        exact Or.inl rfl
      · obtain ⟨ki,kj,li,lj⟩ := apart
        exact Or.inr ⟨_, _, fire_after_disjoint active₂ ⟨ki,kj,li,lj⟩ choice₂ typed₂,
          fire_after_disjoint active₁ ⟨ki.symm,li.symm,kj.symm,lj.symm⟩ choice₁ typed₁⟩

end S8S10
