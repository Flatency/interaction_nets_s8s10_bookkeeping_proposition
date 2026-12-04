import S8S10.FrozenDiscardComponents
import S8S10.DisjointNativeReduction

namespace S8S10.PortOrigin.FrozenDiscardComponents
open RepresentativeFire (PortsDeclared Declares Names)
open FrozenHeadBeta (base initial source rotated afterBeta)
open DisjointNativeReduction (beside Separate)
open FanNativeWires (ends)
open ContractInventory (pins slots)
open ContractWirePath (ends_unique)

/-- Extend a one-to-one assignment on finitely many live addresses to a permutation. -/
private theorem realize (rows : List Nat) (f : Nat → Nat)
    (inj : ∀ i ∈ rows, ∀ j ∈ rows, f i = f j → i = j) :
    ∃ p : Names, ∀ i ∈ rows, p.name i = f i := by
  induction rows with
  | nil => exact ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,by simp⟩
  | cons n tail ih =>
    obtain ⟨p,acts⟩ := ih (fun i a j b => inj i (.tail _ a) j (.tail _ b))
    by_cases seen : n ∈ tail
    · exact ⟨p,fun i m => (List.mem_cons.mp m).elim (fun eq => eq ▸ acts n seen) (acts i)⟩
    · refine ⟨p.adjust (p.name n) (f n),?_⟩
      intro i m
      rcases List.mem_cons.mp m with rfl | live
      · exact p.adjust_at _ _
      · have distinct : i ≠ n := fun eq => seen (eq ▸ live)
        have left : p.name i ≠ p.name n := fun eq => distinct (p.injective eq)
        have right : p.name i ≠ f n := fun eq => distinct
          (inj i (.tail _ live) n (.head _) ((acts i live).symm.trans eq))
        exact (p.adjust_away _ _ i left right).trans (acts i live)

private theorem partialRename {g : Net α} (decl : PortsDeclared g) (f : Nat → Nat)
    (inj : ∀ i a, (i,a) ∈ g.nodes → ∀ j d, (j,d) ∈ g.nodes → f i = f j → i = j) :
    graphOf (g.renameNodes f) = graphOf g := by
  obtain ⟨p,h⟩ := realize (g.nodes.map Prod.fst) f (by
    intro i m j v eq
    obtain ⟨⟨_,a⟩,ma,rfl⟩ := List.mem_map.mp m
    obtain ⟨⟨_,d⟩,md,rfl⟩ := List.mem_map.mp v
    exact inj _ a ma _ d md eq)
  have tag {i t} (m : (i,t) ∈ g.nodes) := h i (List.mem_map_of_mem (f := Prod.fst) m)
  have ep {v} (mem : Declares g v) : renameEndpoint p.name v = renameEndpoint f v := by
    cases v with
    | pin => rfl
    | port i s => obtain ⟨t,m⟩ := mem; exact congrArg (fun n => Endpoint.port n s) (tag m)
  have eq : g.renameNodes p.name = g.renameNodes f := by
    apply (Net.mk.injEq ..).mpr
    constructor
    · apply List.map_congr_left; rintro ⟨i,t⟩ m; exact Prod.ext (tag m) rfl
    · apply List.map_congr_left; intro w m; exact Prod.ext (ep (decl _ m).1) (ep (decl _ m).2)
  rw [←eq]
  exact (graphOf_rename _ _ _ p.left p.right).symm

private theorem mappedNode {g : Net α} {f : Nat → Nat} :
    (n,a) ∈ (g.renameNodes f).nodes ↔ ∃ i, (i,a) ∈ g.nodes ∧ f i = n := by
  constructor
  · intro m
    obtain ⟨⟨i,t⟩,live,eq⟩ := List.mem_map.mp m
    cases eq; exact ⟨i,live,rfl⟩
  · rintro ⟨i,live,rfl⟩; exact List.mem_map.mpr ⟨_,live,rfl⟩

private theorem mappedDeclared {g : Net α} (f : Nat → Nat) (d : PortsDeclared g) :
    PortsDeclared (g.renameNodes f) := by
  have lift (v) (h : Declares g v) : Declares (g.renameNodes f) (renameEndpoint f v) := by
    cases v with
    | pin => trivial
    | port i s => obtain ⟨t,m⟩ := h; exact ⟨t,mappedNode.mpr ⟨i,m,rfl⟩⟩
  rintro _ m
  obtain ⟨⟨e,v⟩,w,rfl⟩ := List.mem_map.mp m
  exact ⟨lift _ (d _ w).1,lift _ (d _ w).2⟩

private theorem namedEnds {g : Net α} {sig : Signature α} (wf : g.WellFormed sig bd) (f : Nat → Nat) :
    (ends (g.renameNodes f).wires).Perm (pins bd.length ++ (g.renameNodes f).nodes.flatMap (slots sig)) := by
  have h := ContractInventory.declared_ends wf
  rw [ContractInventory.keys] at h
  have renamed := h.map (renameEndpoint f)
  simpa [ends,Net.renameNodes,pins,slots,List.flatMap_map,List.map_flatMap,Function.comp_def,renameEndpoint] using renamed

private theorem bodyRange (f : Framing b x) (m : (i,a) ∈ (compileRoot allLAPP b).nodes) :
    (i = 0 ∧ bodyName b x i = base b x+1) ∨
    (0 < i ∧ bodyName b x i = i+2 ∧ i+2 < eraser b) := by
  by_cases z : i = 0
  · subst i; exact .inl ⟨rfl,rfl⟩
  · rw [f.bodyNodes,List.mem_reverse,List.mem_append] at m
    rcases m with ins | bad
    · exact .inr ⟨by omega,by simp [bodyName,z],(f.bodyIds _ ins).2⟩
    · simp [IdentityOperandReduction.rootBuilder,z] at bad

private theorem argRange (f : Framing b x) (m : (i,a) ∈ (FrozenGarbage.net x).nodes) :
    eraser b ≤ argName b i ∧ argName b i < base b x := by
  rw [f.argNodes,List.mem_reverse,List.mem_append] at m
  rcases m with ins | seed
  · exact ⟨by dsimp [argName]; omega,(f.argIds _ ins).2⟩
  · obtain ⟨rfl,rfl⟩ : i = 0 ∧ a = .eraNeg := by simpa [FrozenGarbage.seed] using seed
    simp only [argName,Nat.zero_add]
    exact ⟨Nat.le_refl _,(eraser_bounds f).2⟩

private theorem permRows {g : Net α} {sig : Signature α} (wf : g.WellFormed sig bd) :
    g.nodes.Nodup :=
  List.Pairwise.of_map Prod.fst (fun _ _ ne eq => ne (congrArg Prod.fst eq)) (ReachableNodeIds.of_wellFormed wf)

private theorem mappedRows {g : Net α} {sig : Signature α} (wf : g.WellFormed sig bd) (f : Nat → Nat)
    (inj : ∀ i a, (i,a) ∈ g.nodes → ∀ j d, (j,d) ∈ g.nodes → f i = f j → i = j) :
    (g.renameNodes f).nodes.Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (permRows wf)
  rintro ⟨i,a⟩ ⟨j,d⟩ li lj dif eq
  exact dif (Prod.ext (inj i a li j d lj (Prod.mk.inj eq).1) (Prod.mk.inj eq).2)

private theorem wireImage {g z : Net α} {f : Nat → Nat}
    (lift : ∀ u v, g.HasWire u v → z.HasWire (renameEndpoint f u) (renameEndpoint f v))
    (w : (g.renameNodes f).HasWire u v) : z.HasWire u v := by
  have one {u v} (m : (u,v) ∈ (g.renameNodes f).wires) : z.HasWire u v := by
    obtain ⟨⟨l,r⟩,old,e⟩ := List.mem_map.mp m; cases e
    exact lift _ _ (Or.inl old)
  exact w.elim one (fun m => (one m).symm)

/-- The post-beta graph is exactly the disjoint union of the independently
    compiled closed erasure task and the ordinary rooted body. -/
theorem components (cb : b.Closed) (cx : x.Closed) :
    ∃ dead live, graphOf (afterBeta b x).net = graphOf (beside dead live) ∧ Separate dead live ∧
      graphOf dead = graphOf (FrozenGarbage.net x) ∧ graphOf live = graphOf (compileRoot allLAPP b) ∧
      PortsDeclared dead ∧ PortsDeclared live := by
  classical
  obtain ⟨f⟩ := framing cb x
  let live := (compileRoot allLAPP b).renameNodes (bodyName b x)
  let dead := (FrozenGarbage.net x).renameNodes (argName b)
  let z := (afterBeta b x).net
  have wfb := compileRoot_wellFormed allLAPP b cb
  have wfx := FrozenGarbage.wellFormed cx
  have wfz : z.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed (closedSource cb cx)
    (FrozenHeadBeta.trace (fun _ _ _ => false) (closedSource cb cx)).1.steps
  have sep : Separate dead live := by
    intro i a t m n
    obtain ⟨j,jm,je⟩ := (mappedNode (g := FrozenGarbage.net x) (f := argName b)).mp m
    obtain ⟨k,km,ke⟩ := (mappedNode (g := compileRoot allLAPP b) (f := bodyName b x)).mp n
    have bounds := argRange f jm
    rcases bodyRange f km with ⟨_,h⟩ | ⟨_,h,lt⟩ <;> omega
  have binj : ∀ i a, (i,a) ∈ (compileRoot allLAPP b).nodes → ∀ j d,
      (j,d) ∈ (compileRoot allLAPP b).nodes → bodyName b x i = bodyName b x j → i = j := by
    intro i a l j d r eq
    have high := (eraser_bounds f).2
    rcases bodyRange f l with ⟨l,l'⟩ | ⟨_,l',hi⟩ <;>
      rcases bodyRange f r with ⟨r,r'⟩ | ⟨_,r',hj⟩ <;> omega
  have xinj : ∀ i a, (i,a) ∈ (FrozenGarbage.net x).nodes → ∀ j d,
      (j,d) ∈ (FrozenGarbage.net x).nodes → argName b i = argName b j → i = j :=
    fun _ _ _ _ _ _ => Nat.add_right_cancel
  refine ⟨dead,live,?_,sep,partialRename (.of_wellFormed wfx) _ xinj,
    partialRename (.of_wellFormed wfb) _ binj,mappedDeclared _ (.of_wellFormed wfx),
    mappedDeclared _ (.of_wellFormed wfb)⟩
  have nd : (beside dead live).nodes.Nodup := by
    apply List.nodup_append.mpr
    exact ⟨mappedRows wfx _ xinj,mappedRows wfb _ binj,fun ⟨_,_⟩ d _ l e => sep d (e ▸ l)⟩
  have ns : (beside dead live).nodes.Perm z.nodes := by
    apply List.perm_iff_count.mpr
    rintro ⟨i,t⟩
    have eq : (i,t) ∈ (beside dead live).nodes ↔ (i,t) ∈ z.nodes := by
      change (i,t) ∈ dead.nodes ++ live.nodes ↔ _
      rw [List.mem_append,mappedNode,mappedNode,nodes f]; exact or_comm
    simp only [nd.count,(permRows wfz).count,eq]
  have ef : (ends (beside dead live).wires).Perm (ends z.wires) := by
    have de := namedEnds wfx (argName b)
    have li := namedEnds wfb (bodyName b x)
    change (ends dead.wires).Perm ([] ++ dead.nodes.flatMap (slots nativeSignature)) at de
    change (ends live.wires).Perm ([.pin 0] ++ live.nodes.flatMap (slots nativeSignature)) at li
    have tar := ContractInventory.declared_ends wfz
    rw [ContractInventory.keys] at tar
    change (ends z.wires).Perm ([.pin 0] ++ z.nodes.flatMap (slots nativeSignature)) at tar
    have ranges := ns.flatMap_right (slots nativeSignature)
    change ((dead.nodes ++ live.nodes).flatMap _).Perm _ at ranges
    rw [List.flatMap_append] at ranges
    apply List.Perm.trans _ tar.symm
    change ((dead.wires ++ live.wires).flatMap _).Perm _
    rw [List.flatMap_append]
    apply (de.append li).trans
    simp only [List.nil_append,List.cons_append,List.nil_append]
    exact (List.perm_middle (a := Endpoint.pin 0)).trans (ranges.cons _)
  have forward {u v} (w : (beside dead live).HasWire u v) : z.HasWire u v := by
    rcases (DisjointNativeReduction.wire_beside ..).mp w with w | w
    · exact wireImage (fun _ _ => argWires f cb cx) w
    · exact wireImage (fun _ _ => bodyWires f cb cx) w
  symm
  apply ContractWirePath.graphOf_eq_of_wires (ef.nodup_iff.mpr (ends_unique wfz)) (ends_unique wfz) ns
  intro u v
  refine ⟨forward,fun w => ?_⟩
  obtain ⟨⟨l,r⟩,old,atU⟩ := List.mem_flatMap.mp (ef.mem_iff.mpr (FanNativeWires.end_of_wire w))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at atU
  have finish {e t} (m : (beside dead live).HasWire e t) (h : z.HasWire e v) : (beside dead live).HasWire e v :=
    (unique_mate (ends_unique wfz) (forward m) h) ▸ m
  rcases atU with rfl | rfl
  · exact finish (.inl old) w
  · exact finish (.inr old) w

end S8S10.PortOrigin.FrozenDiscardComponents

