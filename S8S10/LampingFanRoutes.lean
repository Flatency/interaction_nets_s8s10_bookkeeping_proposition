import Lamping.Lamping.ActionCrossingReplay
import Lamping.Lamping.ControlShellEmbeddings
import S8S10.LampingPrefixMeaning

namespace S8S10.PortOrigin.LampingFanRoutes

open Lamping AG
open AG.InitialOffsets (fanAt fanAt_get)

/-- A path actually traverses the indexed fan/fan fragment, starting and
    ending at the indicated auxiliaries with the specified contexts. -/
abbrev Route (i j : Nat) (x y : Bool) (a b : Context) :=
  Nonempty (LocalPath (leftNet .fan .fan i j) (.inl x) (.inr y) a b)

private theorem write (i : Nat) (x : Bool) (a : Context) :
    Traversal i (.op .fan) (.inr x) (.inl ()) a (fanAt i x a) :=
  .direct (InitialOffsets.Event.apply_rel (.fan i x) a)

/-- Keeping both boundary contexts, the two independent traversals agree
    precisely when they produce the same context on the principal wire. -/
theorem route_iff (i j : Nat) (x y : Bool) (a b : Context) :
    Route i j x y a b ↔ fanAt i x a = fanAt j y b := by
  constructor
  · rintro ⟨path⟩
    have shape := path.left_control_shape .fan .fan (Or.inl rfl) i j x y
    obtain ⟨m,left,right⟩ := (leftRoute_labeling_iff ..).mp (shape ▸ path.labeling)
    exact (left.output_unique (write i x a)).symm.trans (right.reverse.output_unique (write j y b))
  · intro same
    exact ⟨leftRoutePath .fan .fan i j x y _ _ _ (write i x a) (same ▸ (write j y b).reverse)⟩

/-- Support on the isolated interface. An enclosing graph can restrict which
    of these boundary contexts are reachable from its actual root. -/
def Crosses (i j : Nat) (x y : Bool) : Prop := ∃ a b, Route i j x y a b

/-- The direct wire of ANN preserves the whole context at its endpoints. -/
theorem ann_route (i : Nat) (x y : Bool) (a b : Context) :
    Route i i x y a b ↔ x = y ∧ a = b := by
  constructor
  · rintro ⟨path⟩
    have shape := path.left_control_shape .fan .fan (Or.inl rfl) i i x y
    obtain ⟨m,left,right⟩ := (leftRoute_labeling_iff ..).mp (shape ▸ path.labeling)
    exact ⟨fan_cancel_same_branch i x y a m b left right,fan_cancel_context i x y a m b left right⟩
  · rintro ⟨rfl,rfl⟩
    exact (route_iff ..).mpr rfl

/-- Replay a crossing through the COMM grid in either direction with the
    same two endpoint contexts, orienting the lower indexed fan first. -/
theorem comm_route (lt : i < j) (x y : Bool) (a b : Context) :
    Route i j x y a b ↔ Labelling (fanRight .fan i j)
      [.inr (.inl (.inl x)),.inl ⟨.inl x,.inr y⟩,.inl ⟨.inr y,.inl ()⟩] a b := by
  constructor
  · rintro ⟨path⟩
    have shape := path.left_control_shape .fan .fan (Or.inl rfl) i j x y
    exact fanAction_cross_replay .fan i j lt x y a b (shape ▸ path.labeling)
  · intro grid
    obtain ⟨m,left,right⟩ := (leftRoute_labeling_iff ..).mp (fanAction_cross_inverse .fan i j lt x y a b grid)
    exact ⟨leftRoutePath .fan .fan i j x y a m b left right⟩

theorem crosses_iff (i j : Nat) (x y : Bool) : Crosses i j x y ↔ i ≠ j ∨ x = y := by
  by_cases equal : i = j
  · subst j
    simp only [ne_self_iff_false,false_or]
    constructor
    · rintro ⟨a,b,path⟩
      exact ((ann_route ..).mp path).1
    · rintro rfl
      exact ⟨Context.empty,Context.empty,(route_iff ..).mpr rfl⟩
  · refine ⟨fun _ => Or.inl equal,fun _ => ?_⟩
    refine ⟨fanAt j y Context.empty,fanAt i x Context.empty,(route_iff ..).mpr ?_⟩
    ext k
    by_cases left : k = i <;> by_cases right : k = j <;> simp_all [fanAt_get]

/-- Compare with the wires of the native RHS. Both the source-side path
    and the native support are computed independently of a proposed oracle. -/
theorem native_support (i j : Nat) (x y : Bool) :
    Patch.supports (decide (i = j)) x y = true ↔ Crosses i j x y := by
  rw [crosses_iff]
  by_cases equal : i = j <;> simp [equal,Patch.supports_ann,Patch.supports_comm]

/-- Even at unequal indices, prescribing both outer contexts can exclude
    every crossing. Existence on the free interface cannot supply a root
    witness for each of its four cells in an enclosing graph. -/
theorem no_empty_crossing (apart : i ≠ j) (x y : Bool) :
    ¬ Route i j x y Context.empty Context.empty := by
  intro path
  have atLeft := congrArg (fun c : Context => c.get i) ((route_iff ..).mp path)
  cases x <;> simp [fanAt_get,apart,InitialOffsets.mark] at atLeft

theorem unequal_of_cross_binding {binding : Bool → Bool → Prop}
    (sound : ∀ x y, binding x y → Crosses i j x y)
    (off : x ≠ y) (seen : binding x y) : i ≠ j :=
  ((crosses_iff ..).mp (sound x y seen)).resolve_right off

/-- A partial binding observation can use the indexed fragment wherever
    both give the same occupancy. Unread cells carry no obligation. -/
theorem fit_of_routes {xs : LampingPrefixObservation.Cells α}
    (align : ∀ x y, (xs x y).isSome = true → (BindingChoice.binding xs x y ↔ Crosses i j x y)) :
    LampingPrefixMeaning.Fits xs (decide (i = j)) :=
  fun x y resolved => (native_support i j x y).trans (align x y resolved).symm

theorem choice_of_routes {xs : LampingPrefixObservation.Cells α} (total : ∀ x y, (xs x y).isSome = true)
    (align : ∀ x y, BindingChoice.binding xs x y ↔ Crosses i j x y) :
    BindingChoice.select xs = some (decide (i = j)) :=
  BindingChoice.select_by_occupancy _ total (fun x y => (align x y).trans (native_support i j x y).symm)

/-- To discharge the public contact certificate it suffices to interpret
    all resolved source cells at this fragment and exhibit one total source
    observation. Other finite source histories may leave cells unread. -/
theorem certified_of_routes (i j : Nat)
    (complete : ∃ xs marks, LampingPrefixObservation.AtContact t r p n xs marks ∧
      ∀ x y, (xs x y).isSome = true)
    (align : ∀ xs marks, LampingPrefixObservation.AtContact t r p n xs marks →
      ∀ x y, (xs x y).isSome = true → (BindingChoice.binding xs x y ↔ Crosses i j x y)) :
    LampingPrefixMeaning.Certified t r p n (decide (i = j)) := by
  obtain ⟨xs,marks,seen,total⟩ := complete
  exact ⟨⟨xs,marks,seen,choice_of_routes total (fun x y => align xs marks seen x y (total x y))⟩,
    fun ys ms hit => fit_of_routes (align ys ms hit)⟩

/-- The four lexical observations in the two original examples constrain
    the relative indices of any single-fragment interpretation. Neither
    side takes a patch choice or a preassigned source index as input. -/
theorem identity_levels (i j : Nat) :
    (∀ x y, identityBinding x y ↔ Crosses i j x y) ↔ i = j := by
  constructor
  · intro aligns
    apply Classical.byContradiction
    intro apart
    exact Bool.noConfusion ((identity_binding_iff false true).mp
      ((aligns false true).mpr ((crosses_iff ..).mpr (Or.inl apart))))
  · rintro rfl x y
    simp [identity_binding_iff,crosses_iff]

theorem open_levels (i j : Nat) :
    (∀ x y, openBinding x y ↔ Crosses i j x y) ↔ i ≠ j := by
  constructor
  · rintro aligns rfl
    have off := (crosses_iff ..).mp ((aligns false true).mp (open_binding false true))
    simp at off
  · intro apart x y
    simp [open_binding,crosses_iff,apart]

end S8S10.PortOrigin.LampingFanRoutes
