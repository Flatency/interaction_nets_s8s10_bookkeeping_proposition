import S8S10.LineageOrders

namespace S8S10.PortOrigin.Lineage.Square

open Orders (Site Ordered)

/-- Each local index contributes the value computed for that index. In particular,
the lookup is none when a physical cell is born without a provenance label. -/
private theorem lookup_local (nodes : List (Nat × Tag)) (base : Nat) (value : Nat → Option Label)
    (member : (k,t) ∈ nodes) :
    (nodes.filterMap (fun (n,_) => (value n).map (fun label => (base+n,label)))).lookup (base+k)
      = value k := by
  induction nodes with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨j,u⟩ := head
    by_cases eq : j = k
    · subst j
      cases h : value k with
      | some lab => simp [h]
      | none =>
        simp only [h, Option.map_none, List.filterMap_cons_none]
        apply List.lookup_eq_none_iff.mpr
        intro pair inTail
        obtain ⟨⟨n,a⟩,_, found⟩ := List.mem_filterMap.mp inTail
        obtain ⟨lab,hl,rfl⟩ := Option.map_eq_some_iff.mp found
        have ne : k ≠ n := by rintro rfl; simp [h] at hl
        simp [ne]
    · have tailMem : (k,t) ∈ tail := (List.mem_cons.mp member).resolve_left (by simp [Ne.symm eq])
      have skip : (base + k == base + j) = false := by simp [Ne.symm eq]
      cases h : value j <;> simp [h, List.lookup_cons, skip, ih tailMem]

/-- A fresh ID cannot inherit an old entry, even when this RHS deliberately
omits a label (for instance for an eraser). -/
private theorem transport_birth (f : Frame) (book : Labels) (rhs : Net Tag)
    (selected : nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative = some rhs)
    (supported : ∀ id label, (id,label) ∈ book → ∃ t, (id,t) ∈ f.before.nodes)
    (member : (k,t) ∈ rhs.nodes) :
    (transport book f).lookup (f.before.nextId+k) = newborn book f rhs k := by
  have fresh :
      (book.filter fun (id,_) => id != f.positiveId && id != f.negativeId).lookup
        (f.before.nextId+k) = none := by
    apply List.lookup_eq_none_iff.mpr
    rintro ⟨id,lab⟩ found
    obtain ⟨t,ht⟩ := supported id lab (List.mem_filter.mp found).1
    simpa using (f.before.fresh_disjoint ht k).symm
  simp only [transport, selected, List.lookup_append, fresh, Option.or_none, bornLabels]
  exact lookup_local rhs.nodes _ _ member

/-- Birth depends on the two consumed parents, the chosen action, and the
local patch geometry. The allocator and other cells do not occur in this computation. -/
theorem newborn_congr {l l' : Labels} {f f' : Frame} {rhs : Net Tag} (k : Nat)
    (pos : l.lookup f.positiveId = l'.lookup f'.positiveId)
    (neg : l.lookup f.negativeId = l'.lookup f'.negativeId)
    (action : f.action = f'.action) :
    newborn l f rhs k = newborn l' f' rhs k := by
  unfold newborn
  rw [action]
  by_cases d : f'.action.positive == .dupPos <;> by_cases z : k == 0 <;>
    by_cases a : f'.action.positive == .lam <;> simp [d,z,a,pos,neg]

theorem birth_lookup (step : RefFire o r f u) (support : Supported I r)
    (selected : nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative = some rhs)
    (member : (k,t) ∈ rhs.nodes) :
    (history I u.past).lookup (f.before.nextId+k) = newborn (history I r.past) f rhs k := by
  cases step
  exact transport_birth _ _ _ selected support member

private theorem framePatch {s : Site} (ready : s.Ready I r) :
    let f := s.frame I r
    nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative = some (s.rhs I r) :=
  (actual_patch ..).trans (s.selected ready)

private theorem old_along (xy : Ordered I r x y) (old : (k,t) ∈ r.net.nodes)
    (xp : k ≠ x.p) (xn : k ≠ x.n) (yp : k ≠ y.p) (yn : k ≠ y.n) :
    (history I (y.after I (x.after I r)).past).lookup k = (history I r.past).lookup k :=
  (history_after_other xy.secondFire (contract_retains_node old xp xn) yp yn).trans
    (history_after_other xy.firstFire old xp xn)

/-- Compare the offspring of x by their local RHS index in each allocation.
When x runs first, its fresh node survives y. When x runs second, its parents
survive y and give exactly the same inputs to the birth computation. -/
private theorem born_across (support : Supported I r) (hx : x.Ready I r) (hy : y.Ready I r)
    (xy : Ordered I r x y) (yx : Ordered I r y x) (apart : DisjointPair y.p y.n x.p x.n)
    (member : (k,t) ∈ (x.rhs I r).nodes) :
    (history I (y.after I (x.after I r)).past).lookup (r.net.nextId+k) =
      (history I (x.after I (y.after I r)).past).lookup ((y.after I r).net.nextId+k) := by
  have born : (r.net.nextId+k,t) ∈ (x.after I r).net.nodes :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(k,t),member,rfl⟩)
  have yPos := r.net.fresh_disjoint hy.active.2.1 k
  have yNeg := r.net.fresh_disjoint hy.active.2.2.1 k
  have member' : (k,t) ∈ (x.rhs I (y.after I r)).nodes := yx.sameRhs ▸ member
  calc
    _ = (history I (x.after I r).past).lookup (r.net.nextId+k) :=
      history_after_other xy.secondFire born yPos.symm yNeg.symm
    _ = newborn (history I r.past) (x.frame I r) (x.rhs I r) k :=
      birth_lookup xy.firstFire support (framePatch hx) member
    _ = newborn (history I (y.after I r).past) (x.frame I (y.after I r))
          (x.rhs I (y.after I r)) k := by
      rw [yx.sameRhs]
      apply newborn_congr
      · exact (history_after_other yx.firstFire hx.active.2.1 apart.1 apart.2.1).symm
      · exact (history_after_other yx.firstFire hx.active.2.2.1 apart.2.2.1 apart.2.2.2).symm
      · exact yx.sameAction.symm
    _ = _ := (birth_lookup yx.secondFire (supported_step support yx.firstFire)
      (framePatch yx.secondReady) member').symm

/-- Label equality at every surviving cell of the two-step square. Old cells are
named by their input ID; newborns are named by producing site and RHS-local ID. -/
structure OriginsAgree (I : Input) (r : RefState) (x y : Site) : Prop where
  old : ∀ k t, (k,t) ∈ r.net.nodes → k ≠ x.p → k ≠ x.n → k ≠ y.p → k ≠ y.n →
    (history I (y.after I (x.after I r)).past).lookup k =
    (history I (x.after I (y.after I r)).past).lookup k
  bornX : ∀ k t, (k,t) ∈ (x.rhs I r).nodes →
    (history I (y.after I (x.after I r)).past).lookup (r.net.nextId+k) =
    (history I (x.after I (y.after I r)).past).lookup ((y.after I r).net.nextId+k)
  bornY : ∀ k t, (k,t) ∈ (y.rhs I r).nodes →
    (history I (y.after I (x.after I r)).past).lookup ((x.after I r).net.nextId+k) =
    (history I (x.after I (y.after I r)).past).lookup (r.net.nextId+k)

theorem swap_origins (support : Supported I r) (hx : x.Ready I r) (hy : y.Ready I r)
    (apart : DisjointPair x.p x.n y.p y.n) (xy : Ordered I r x y) (yx : Ordered I r y x) :
    OriginsAgree I r x y := by
  have reverse : DisjointPair y.p y.n x.p x.n :=
    ⟨apart.1.symm,apart.2.2.1.symm,apart.2.1.symm,apart.2.2.2.symm⟩
  refine ⟨?_, fun _ _ => born_across support hx hy xy yx reverse, ?_⟩
  · intro k t old xp xn yp yn
    exact (old_along xy old xp xn yp yn).trans (old_along yx old yp yn xp xn).symm
  · intro k t mem
    exact (born_across support hy hx yx xy apart mem).symm

/-- At a reachable state, two disjoint resolved sites give both real reference
traces and equal provenance on all residents and both patches' offspring.
The prefix may have used any oracle. -/
theorem reachable_square (pre : Schedule.Steps (RefStep o) k ⟨I.net, []⟩ r)
    (hx : x.Ready I r) (hy : y.Ready I r) (apart : DisjointPair x.p x.n y.p y.n) :
    Ordered I r x y ∧ Ordered I r y x ∧ OriginsAgree I r x y := by
  obtain ⟨xy,yx⟩ := Orders.disjoint_orders hx hy apart
  exact ⟨xy,yx,swap_origins (supported_reachable pre) hx hy apart xy yx⟩

theorem distinct_reachable_square (pre : Schedule.Steps (RefStep o) k ⟨I.net, []⟩ r)
    (wf : r.net.WellFormed nativeSignature boundary) (hx : x.Ready I r) (hy : y.Ready I r)
    (distinct : x ≠ y) : Ordered I r x y ∧ Ordered I r y x ∧ OriginsAgree I r x y :=
  reachable_square pre hx hy (Orders.disjoint_of_distinct wf hx hy distinct)

end S8S10.PortOrigin.Lineage.Square
