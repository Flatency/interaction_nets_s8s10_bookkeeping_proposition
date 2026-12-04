import S8S10.CompiledForks

namespace S8S10.Compiler.BinderUsePartition

/-- In-order keys for the forks of one binder. Each key is the source
    occurrence immediately to the right of the cut made by its fork. -/
def Tree.boundaries (key : α → β) : Tree α → List (β × Nat)
  | .erase _ | .leaf _ => []
  | .fork id l r => l.boundaries key ++
      ((r.uses.head?.toList.map (fun x => (key x,id))) ++ r.boundaries key)

/-- There is one cut before every use except the first, for any arity. -/
theorem Tree.boundary_keys (key : α → β) (t : Tree α) (bal : t.Balanced) :
    (t.boundaries key).map Prod.fst = t.uses.tail.map key := by
  induction t with
  | erase => rfl
  | leaf => rfl
  | fork n l r left right =>
    have nl := bal.1
    have nr := bal.2.1
    simp only [Tree.boundaries,List.map_append,Tree.uses,left bal.2.2.2.1,right bal.2.2.2.2]
    cases hl : l.uses with
    | nil => simp [hl] at nl
    | cons a as =>
      cases hr : r.uses with
      | nil => simp [hr] at nr
      | cons b bs => simp

private theorem boundary_of_find (key : α → β) {id : Nat} {t : Tree α} (found : t.find id = some (l,r))
    (atHead : r.uses.head?.map key = some k) : (k,id) ∈ t.boundaries key := by
  induction t with
  | erase => cases found
  | leaf => cases found
  | fork n a b left right =>
    by_cases eq : n = id
    · cases eq
      obtain ⟨rfl,rfl⟩ := (Prod.mk.inj (Option.some.inj (by simpa only [Tree.find,if_pos rfl] using found)))
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp atHead
      simp [Tree.boundaries,hx]
    · simp only [Tree.find,if_neg eq] at found
      cases ha : a.find id with
      | none =>
        have hit : b.find id = some (l,r) := by simpa [ha] using found
        simp [Tree.boundaries,right hit]
      | some pair =>
        obtain rfl : pair = (l,r) := by simpa [ha] using found
        simp [Tree.boundaries,left ha]

private theorem unique_value {pairs : List (β × Nat)} (unique : (pairs.map Prod.fst).Nodup)
    (one : (k,i) ∈ pairs) (two : (k,j) ∈ pairs) : i = j := by
  induction pairs with
  | nil => simp at one
  | cons head tail ih =>
    obtain ⟨a,n⟩ := head
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp one with eq | h <;> rcases List.mem_cons.mp two with eq' | h'
    · exact congrArg Prod.snd (eq.trans eq'.symm)
    · cases eq
      exact False.elim (fresh (List.mem_map.mpr ⟨_,h',rfl⟩))
    · cases eq'
      exact False.elim (fresh (List.mem_map.mpr ⟨_,h,rfl⟩))
    · exact ih rest h h'

theorem Tree.boundary_node (key : α → β) {t : Tree α} (mem : (k,i) ∈ t.boundaries key) :
    (i,.dupNeg) ∈ t.nodes := by
  induction t with
  | erase => cases mem
  | leaf => cases mem
  | fork n l r left right =>
    rcases List.mem_append.mp mem with hl | rest
    · simp [Tree.nodes,left hl]
    rcases List.mem_append.mp rest with root | hr
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp root
      have same : n = i := congrArg Prod.snd eq
      simp [Tree.nodes,same]
    · simp [Tree.nodes,right hr]

/-- Within one binder tree its cut occurrence identifies its physical fork.
    The key is read from the source, independently of the allocation base. -/
theorem Tree.fork_identified_by_cut (key : α → β) {t : Tree α} (balanced : t.Balanced)
    (distinct : (t.uses.map key).Nodup)
    (atI : t.find i = some (li,ri)) (atJ : t.find j = some (lj,rj))
    (cutI : ri.uses.head?.map key = some site) (cutJ : rj.uses.head?.map key = some site) : i = j := by
  have unique : ((t.boundaries key).map Prod.fst).Nodup := by
    rw [t.boundary_keys key balanced]
    cases h : t.uses with
    | nil => simp
    | cons x xs => rw [h,List.map_cons] at distinct; exact (List.nodup_cons.mp distinct).2
  exact unique_value unique (boundary_of_find key atI cutI) (boundary_of_find key atJ cutJ)

end S8S10.Compiler.BinderUsePartition

namespace S8S10.Compiler
open BinderUsePartition
open PortOrigin.Source (Addr)

/-- The static fork keys of this binder in allocation-independent in-order.
    The attached numbers are used only to access the corresponding physical cells. -/
def binderCuts (A : Placement) (path : Addr) (sink : Endpoint) (s : Builder) (b : Term) :=
  let sites := useLocations A path sink s 0 b
  (layout (emit A path sink s b).1.next sites).boundaries Prod.fst

/-- Membership in the cut table is exactly membership in the freshly emitted
    DUP− nodes, including all interior levels of the binder's physical tree. -/
theorem binder_cut_domain (b : Term) (A path sink s) (src : Endpoint) (id : Nat) :
    let body := emit A path sink s b
    (∃ site, (site,id) ∈ binderCuts A path sink s b) ↔
      (id,.dupNeg) ∈ allocated body.1 (bindTree body.1 src (binderSinks body.2)) := by
  let sites := useLocations A path sink s 0 b
  let before := (emit A path sink s b).1
  let tree := layout before.next sites
  have physical := binder_locations b A path sink s
  dsimp only
  rw [← physical,allocated_eq Prod.snd]
  change (∃ site, (site,id) ∈ tree.boundaries Prod.fst) ↔ (id,.dupNeg) ∈ tree.nodes
  constructor
  · rintro ⟨_,hit⟩
    exact Tree.boundary_node _ hit
  · intro live
    obtain ⟨l,r,found,split⟩ := fork_at Prod.snd before src sites id
      ((allocated_eq Prod.snd before src sites).symm ▸ live)
    cases hr : r.uses with
    | nil => have h := split.nonemptyRight; simp [hr] at h
    | cons x tail => exact ⟨x.1,boundary_of_find _ found (by simp [hr])⟩

private theorem cut_sites (b : Term) (A path sink s) :
    (binderCuts A path sink s b).map Prod.fst = (lexicalSites 0 b).tail := by
  let sites := useLocations A path sink s 0 b
  let n := (emit A path sink s b).1.next
  obtain ⟨leaves,bal,_⟩ := layout_spec n sites
  change ((layout n sites).boundaries Prod.fst).map Prod.fst = _
  rw [Tree.boundary_keys _ _ bal,leaves,← location_paths b A path sink s 0]
  change sites.tail.map Prod.fst = (sites.map Prod.fst).tail
  cases sites <;> rfl

private theorem cuts_nodup (b : Term) (A path sink s) : ((binderCuts A path sink s b).map Prod.fst).Nodup := by
  have distinct := location_paths_nodup b A path sink s 0
  rw [location_paths] at distinct
  rw [cut_sites]
  cases h : lexicalSites 0 b with
  | nil => simp
  | cons x xs => rw [h] at distinct; exact (List.nodup_cons.mp distinct).2

/-- The same source cut identifies exactly one entry in any other compilation
    of this binder body, even with different sinks, allocators and APP placements. -/
theorem binder_cut_across_placements {b : Term} (here : (site,i) ∈ binderCuts A path sink s b)
    (other : Placement) (atPath : Addr) (atSink : Endpoint) (atBuilder : Builder) :
    ∃ j, (site,j) ∈ binderCuts other atPath atSink atBuilder b ∧
      ∀ k, (site,k) ∈ binderCuts other atPath atSink atBuilder b → k = j := by
  have mem : site ∈ (binderCuts A path sink s b).map Prod.fst := List.mem_map.mpr ⟨(site,i),here,rfl⟩
  rw [cut_sites,← cut_sites b other atPath atSink atBuilder] at mem
  obtain ⟨⟨_,j⟩,hit,rfl⟩ := List.mem_map.mp mem
  exact ⟨j,hit,fun _ hk => unique_value (cuts_nodup ..) hk hit⟩

end S8S10.Compiler

namespace S8S10.Compiler.CompiledForks
open PortOrigin.Source (Addr)

/-- An initial label expressed entirely in source addresses. The allocation
    number is used only to select the cell whose label is being initialized. -/
def cutLabel (A : Placement) (t : Term) (id : Nat) : Option (Addr × Addr) := do
  let d ← rootLookup A t id
  let (p,_) ← d.right.uses.head?
  return (d.owner,d.owner ++ .body :: p)

theorem cutLabel_spec {id : Nat} (live : (id,.dupNeg) ∈ (compileRoot A t).nodes) :
    ∃ owner cut, cutLabel A t id = some (owner,cut) ∧ PortOrigin.Source.binderAt t cut = some owner := by
  obtain ⟨d,hit,valid⟩ := compileRoot_fork A t id live
  cases hr : d.right.uses with
  | nil => have h := valid.split.nonemptyRight; simp [hr] at h
  | cons first rest =>
    refine ⟨d.owner,d.owner ++ .body :: first.1,by simp [cutLabel,hit,hr],valid.absolute_binder ?_⟩
    rw [List.map_append,hr,List.map_cons]
    exact List.mem_append_right _ (List.mem_cons_self ..)

theorem cutLabel_domain (A : Placement) (t : Term) (id : Nat) :
    (cutLabel A t id).isSome ↔ (id,.dupNeg) ∈ (compileRoot A t).nodes := by
  constructor
  · intro h
    apply (rootLookup_domain A t id).mp
    cases hit : rootLookup A t id <;> simp_all [cutLabel]
  · intro live
    obtain ⟨_,_,h,_⟩ := cutLabel_spec live
    simp [h]

end S8S10.Compiler.CompiledForks
