import S8S10.RepresentativeTraces
import S8S10.Problem

namespace S8S10.ReachableNodeIds

theorem of_wellFormed {g : Net α} (wf : g.WellFormed sig boundary) : (g.nodes.map Prod.fst).Nodup := by
  simp only [Net.WellFormed,Net.wellFormedB,Bool.and_eq_true,decide_eq_true_eq] at wf
  exact wf.1.1.1

private theorem map_injective (f : Nat → Nat) (inj : Function.Injective f) {ns : List Nat}
    (uniq : ns.Nodup) : (ns.map f).Nodup :=
  List.Pairwise.map f (fun _ _ ne eq => ne (inj eq)) uniq

/-- Filtering removes old addresses; the local offsets inject into a disjoint
    interval above every old address. No wire assumptions are required. -/
theorem contract_nodup (sig : Signature α) (g rhs : Net α) (i j : Nat) (a b : α)
    (hg : (g.nodes.map Prod.fst).Nodup) (hr : (rhs.nodes.map Prod.fst).Nodup) :
    ((contract sig g i j a b rhs).nodes.map Prod.fst).Nodup := by
  let old := g.nodes.filter (fun node => node.1 != i && node.1 != j)
  let allocated := (rhs.nodes.map Prod.fst).map (g.nextId + ·)
  have separate : ((old.map Prod.fst) ++ allocated).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hg.sublist (List.filter_sublist.map _),map_injective _ (fun _ _ => Nat.add_left_cancel) hr,?_⟩
    intro x hx y hy
    obtain ⟨⟨n,t⟩,retained,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
    exact g.fresh_disjoint (List.mem_filter.mp retained).1 k
  simpa only [contract,old,allocated,List.map_append,List.map_map,Function.comp_def] using separate

/-- The physical graph quotient preserves distinct node addresses, including
    across a change of representative between two consecutive firings. -/
def graphUnique : Graph α → Prop :=
  Quot.lift (fun g => (g.nodes.map Prod.fst).Nodup) (by
    intro g h pres
    apply propext
    change (g.nodes.map Prod.fst).Nodup ↔ (h.nodes.map Prod.fst).Nodup
    cases pres with
    | rename f inv l r =>
      have eq : ((g.renameNodes f).nodes.map Prod.fst) = (g.nodes.map Prod.fst).map f := by
        simp only [Net.renameNodes,List.map_map,Function.comp_def]
      rw [eq]
      constructor
      · exact map_injective f (fun _ _ e => by simpa only [l] using congrArg inv e)
      · intro uniq
        have back := map_injective inv (fun _ _ e => by simpa only [r] using congrArg f e) uniq
        simpa [List.map_map,Function.comp_def,l] using back
    | order ns _ => exact (ns.map Prod.fst).nodup_iff
    | flip => rfl)

theorem graph_prefix {B : Machine R M} (path : Schedule.Steps (PhysStep B) k s t)
    (initial : graphUnique s) : graphUnique t := by
  induction path with
  | nil => exact initial
  | cons edge _ ih =>
    obtain ⟨_,step⟩ := edge
    apply ih
    cases step with
    | fire _ rule => exact contract_nodup _ _ _ _ _ _ _ initial (of_wellFormed (B.typed _ _ _ rule))

theorem ref_prefix (path : Schedule.Steps (RefStep o) k s t) (input : (s.net.nodes.map Prod.fst).Nodup) :
    (t.net.nodes.map Prod.fst).Nodup := by
  induction path with
  | nil => exact input
  | cons edge _ ih =>
    obtain ⟨_,step⟩ := edge
    cases step with
    | fire _ selected => exact ih (contract_nodup _ _ _ _ _ _ _ input
        (of_wellFormed (nativeRhs_valid _ _ _ _ selected)))

/-- Closed source compilation supplies the initial invariant for *every*
    implementation. The final representative can be chosen arbitrarily. -/
theorem implementation_prefix (B : Implementation R M) (closed : t.Closed)
    (path : Schedule.Steps (PhysStep B.toMachine) k (graphOf (B.initial A t)) (graphOf h)) :
    (h.nodes.map Prod.fst).Nodup := graph_prefix path (of_wellFormed (B.initialWF A t closed))

theorem live_representative {B : Implementation R M} (s : Live B) (rep : graphOf h = s.val) :
    (h.nodes.map Prod.fst).Nodup := by
  obtain ⟨_,A,t,k,closed,path⟩ := s
  apply implementation_prefix B closed
  simpa only [rep] using path

end S8S10.ReachableNodeIds

namespace S8S10.RepresentativeLift

theorem RawFire.nodeIds {B : Machine R M} (edge : RawFire B g c h)
    (input : (g.nodes.map Prod.fst).Nodup) : (h.nodes.map Prod.fst).Nodup := by
  cases edge with
  | fire _ rule =>
    exact ReachableNodeIds.contract_nodup _ _ _ _ _ _ _ input (ReachableNodeIds.of_wellFormed (B.typed _ _ _ rule))

theorem raw_trace_nodeIds {B : Machine R M} (path : Schedule.Trace (RawFire B) cs g h)
    (input : (g.nodes.map Prod.fst).Nodup) : (h.nodes.map Prod.fst).Nodup := by
  induction path with
  | nil => exact input
  | cons step _ ih => exact ih (step.nodeIds input)

theorem raw_prefix_nodeIds {B : Machine R M}
    (path : Schedule.Steps (Schedule.Unlabelled (RawFire B)) k g h)
    (input : (g.nodes.map Prod.fst).Nodup) : (h.nodes.map Prod.fst).Nodup := by
  induction path with
  | nil => exact input
  | cons edge _ ih => exact ih (edge.choose_spec.nodeIds input)

end S8S10.RepresentativeLift
