import S8S10.ReturnForkPartition

namespace S8S10.PortOrigin.ReturnForkIdentity

open Source (Addr)
open Compiler.BinderUsePartition (Tree layout)
open Compiler.CompiledForks (rootLookup Origin)
open GroupedRequestMachine (absoluteUses)

private theorem alternatives (hit : Tree.find i (.fork n a b) = some (l,r)) :
    (n = i ∧ a = l ∧ b = r) ∨ a.find i = some (l,r) ∨ b.find i = some (l,r) := by
  by_cases e : n = i
  · exact Or.inl ⟨e,by simpa [Tree.find,e] using hit⟩
  · simp only [Tree.find,if_neg e] at hit
    cases h : a.find i with
    | none => exact .inr (.inr (by simpa [h] using hit))
    | some pair =>
      obtain rfl : pair = (l,r) := by simpa [h] using hit
      exact .inr (.inl rfl)

private theorem descendant {a l r : Tree α} (hit : a.find i = some (l,r))
    (h : z ∈ l.uses.map key ∨ z ∈ r.uses.map key) : z ∈ a.uses.map key := by
  induction a with
  | leaf | erase => contradiction
  | fork n a b ih ij =>
    rw [Tree.uses,List.map_append,List.mem_append]
    rcases alternatives hit with ⟨_,rfl,rfl⟩ | left | right
    · exact h
    · exact Or.inl (ih left)
    · exact Or.inr (ij right)

/-- The least common ancestor of two leaves in a tree with distinct keys. -/
private def ancestor [DecidableEq β] (key : α → β) (x y : β) : Tree α → Option Nat
  | .erase _ | .leaf _ => none
  | .fork n a b =>
    if x ∈ a.uses.map key ∧ y ∈ a.uses.map key then ancestor key x y a
    else if x ∈ b.uses.map key ∧ y ∈ b.uses.map key then ancestor key x y b
    else some n

private theorem ancestor_of_split {a l r : Tree α} [DecidableEq β] {key : α → β}
    (nd : (a.uses.map key).Nodup) (hit : a.find i = some (l,r))
    (hx : x ∈ l.uses.map key) (hy : y ∈ r.uses.map key) : ancestor key x y a = some i := by
  induction a with
  | leaf | erase => contradiction
  | fork n a b ih ij =>
    obtain ⟨na,nb,dis⟩ := List.nodup_append.mp (show (a.uses.map key ++ b.uses.map key).Nodup by
      simpa only [Tree.uses,List.map_append] using nd)
    rcases alternatives hit with ⟨rfl,rfl,rfl⟩ | sub | sub
    · have ao : y ∉ a.uses.map key := fun mem => dis y mem y hy rfl
      have bo : x ∉ b.uses.map key := fun mem => dis x hx x mem rfl
      simp [ancestor,ao,bo]
    · have ax := descendant sub (Or.inl hx)
      have ay := descendant sub (Or.inr hy)
      simp [ancestor,ax,ay,ih na sub]
    · have bx := descendant sub (Or.inl hx)
      have by_ := descendant sub (Or.inr hy)
      have ao : x ∉ a.uses.map key := fun mem => dis x mem x bx rfl
      simp [ancestor,ao,bx,by_,ij nb sub]

/-- Both diagonal intersections identify one fork of the binder tree. -/
theorem tree {a l r u v : Tree α} [DecidableEq β] {key : α → β}
    (distinct : (a.uses.map key).Nodup)
    (one : a.find i = some (l,r)) (two : a.find j = some (u,v))
    (left : ∃ x ∈ l.uses.map key, x ∈ u.uses.map key)
    (right : ∃ y ∈ r.uses.map key, y ∈ v.uses.map key) : i = j := by
  obtain ⟨x,lx,ux⟩ := left
  obtain ⟨y,ry,vy⟩ := right
  exact Option.some.inj ((ancestor_of_split distinct one lx ry).symm.trans (ancestor_of_split distinct two ux vy))

private theorem binder_tree (b : Term) (A path sink s start)
    (one : (layout start (Compiler.useLocations A path sink s 0 b)).find i = some (l,r))
    (two : (layout start (Compiler.useLocations A path sink s 0 b)).find j = some (u,v))
    (left : ReturnForkPartition.Common (l.uses.map Prod.fst) (u.uses.map Prod.fst))
    (right : ReturnForkPartition.Common (r.uses.map Prod.fst) (v.uses.map Prod.fst)) : i = j := by
  apply tree _ one two left right
  rw [(Compiler.BinderUsePartition.layout_spec ..).1]
  exact Compiler.location_paths_nodup ..

private theorem lookup (t : Term)
    (one : Compiler.CompiledForks.lookup A i path sink s t = some d)
    (two : Compiler.CompiledForks.lookup A j path sink s t = some e)
    (owner : d.owner = e.owner)
    (left : ReturnForkPartition.Common (d.left.uses.map Prod.fst) (e.left.uses.map Prod.fst))
    (right : ReturnForkPartition.Common (d.right.uses.map Prod.fst) (e.right.uses.map Prod.fst)) : i = j := by
  induction t generalizing d e path sink s with
  | var => contradiction
  | lam b ih =>
    simp only [Compiler.CompiledForks.lookup] at one two
    split at one <;> split at two
    · obtain ⟨⟨_,_⟩,h,rfl⟩ := Option.map_eq_some_iff.mp one
      obtain ⟨⟨_,_⟩,k,rfl⟩ := Option.map_eq_some_iff.mp two
      exact binder_tree b _ _ _ _ _ h k left right
    · obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp one
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp two
      cases owner
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp one
      obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp two
      cases owner
    · obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp one
      obtain ⟨_,k,rfl⟩ := Option.map_eq_some_iff.mp two
      exact ih h k (List.cons.inj owner).2 left right
  | app f a hf ha =>
    simp only [Compiler.CompiledForks.lookup] at one two
    cases mode : A path <;> simp only [mode,Bool.false_eq_true,↓reduceIte] at one two <;>
      split at one <;> split at two <;>
      obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp one <;>
      obtain ⟨_,k,rfl⟩ := Option.map_eq_some_iff.mp two <;>
      first | exact hf h k (List.cons.inj owner).2 left right |
        exact ha h k (List.cons.inj owner).2 left right | cases owner

private theorem valid (hit : rootLookup A t i = some d) :
    let g := compileRoot A t
    Compiler.CompiledForks.Valid t ⟨g.nextId,g.nodes,g.wires⟩ i d := by
  have live := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)
  obtain ⟨_,got,ok⟩ := Compiler.CompiledForks.compileRoot_fork A t i live
  cases Option.some.inj (got.symm.trans hit)
  exact ok

private theorem bound (found : rootLookup A t i = some d) (atUse : x ∈ absoluteUses d b) :
    Source.binderAt t x = some d.owner := by
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp atUse
  apply (valid found).absolute_binder
  apply List.mem_map_of_mem
  cases b
  · exact List.mem_append_left _ mem
  · exact List.mem_append_right _ mem

private theorem relative (owner : d.owner = e.owner) (h : ReturnForkPartition.Common (absoluteUses d b) (absoluteUses e b)) :
    ReturnForkPartition.Common
      ((if b then d.right else d.left).uses.map Prod.fst) ((if b then e.right else e.left).uses.map Prod.fst) := by
  obtain ⟨_,h1,h2⟩ := h
  obtain ⟨u,m1,rfl⟩ := List.mem_map.mp h1
  obtain ⟨v,m2,eq⟩ := List.mem_map.mp h2
  have same : v.1 = u.1 := by simpa [owner] using eq
  exact ⟨u.1,List.mem_map_of_mem m1,same ▸ List.mem_map_of_mem m2⟩

/-- For one compilation, common uses in both matching arms identify a single
    physical fork. Either common use also determines the lexical owner. -/
theorem compiled (one : rootLookup A t i = some d) (two : rootLookup A t j = some e)
    (left : ReturnForkPartition.Common (absoluteUses d false) (absoluteUses e false))
    (right : ReturnForkPartition.Common (absoluteUses d true) (absoluteUses e true)) : i = j := by
  obtain ⟨x,hx,kx⟩ := left
  have owner := Option.some.inj ((bound one hx).symm.trans (bound two kx))
  exact lookup t one two owner (relative (b := false) owner ⟨x,hx,kx⟩) (relative owner right)

private theorem orders (f : Bool → Bool) (onto : Function.Surjective f) :
    (f false = false ∧ f true = true) ∨ (f false = true ∧ f true = false) := by
  have h := onto false
  have h' := onto true
  cases l : f false <;> cases r : f true <;> simp_all [Bool.exists_bool]

private theorem ordered_identity (one : rootLookup A t i = some d) (two : rootLookup A t j = some e)
    (row : Function.Surjective lr) (col : Function.Surjective cr)
    (both : ∀ b : Bool, ReturnForkPartition.Common (absoluteUses d (lr b)) (absoluteUses e (cr b))) :
    i = j ∧ ∀ b, lr b = cr b := by
  have left := both false
  have right := both true
  obtain ⟨x,hx,kx⟩ := both false
  have owner := Option.some.inj ((bound one hx).symm.trans (bound two kx))
  have off := ReturnForkPartition.ordered_forks one two owner
  rcases orders lr row with ⟨lf,lt⟩ | ⟨lf,lt⟩ <;>
    rcases orders cr col with ⟨cf,ct⟩ | ⟨cf,ct⟩ <;>
    rw [lf,cf] at left <;> rw [lt,ct] at right
  · exact ⟨compiled one two left right,by intro b; cases b <;> simp [*]⟩
  · exact False.elim (off ⟨left,right⟩)
  · exact False.elim (off ⟨right,left⟩)
  · exact ⟨compiled one two right left,by intro b; cases b <;> simp [*]⟩

/-- One original splitter and one arm permutation account for both sides. -/
def SameFork (t : Term) (g : Net Tag) (f : BodyReturnDomain.Focus) : Prop :=
  ∃ id d, ∃ order : Bool → Bool, rootLookup (SourcePlacementRecovery.fromGraph g) t id = some d ∧
    Function.Surjective order ∧ ∀ b, AffineReturnPorts.sites f.row b = absoluteUses d (order b) ∧
      AffineReturnPorts.sites f.col b = absoluteUses d (order b)

/-- Two occupied diagonal cells recover the original fork and its orientation
    directly from the frozen APP/LAM producers, including copied producers. -/
theorem same_of_diagonal (input : Readback.graphInput? (graphOf g) = some t)
    (found : MultiOwnerBodyReturn.fromKey t g k = some f)
    (diag : ∀ b, BindingChoice.binding (ReturnPortAgreement.cells f) b b) : SameFork t g f := by
  obtain ⟨_,_,_,_,hl,hr,_,_,row,col⟩ := ReturnSocketGeometry.key_data found
  obtain ⟨i,d,lr,one,lonto,rs⟩ := ReturnForkPartition.request_origin input hl rfl
  obtain ⟨j,e,cr,two,conto,cs⟩ := ReturnForkPartition.request_origin input hr rfl
  have rows (b : Bool) := (ReturnRequestGroups.reqMarks_sites row b).trans (rs b)
  have cols (b : Bool) := (ReturnRequestGroups.reqMarks_sites col b).trans (cs b)
  have occupied (b : Bool) : ReturnForkPartition.Common (absoluteUses d (lr b)) (absoluteUses e (cr b)) := by
    simpa [BindingChoice.binding,ReturnPortAgreement.cells,ReturnForkPartition.Common,rows,cols] using diag b
  obtain ⟨rfl,same⟩ := ordered_identity one two lonto conto occupied
  cases Option.some.inj (one.symm.trans two)
  exact ⟨_,_,lr,one,lonto,fun b => ⟨rows b,(same b) ▸ cols b⟩⟩

private theorem inhabited (hit : rootLookup A t i = some d) (b : Bool) : ∃ x, x ∈ absoluteUses d b := by
  have positive : 0 < (absoluteUses d b).length := by
    have v := valid hit
    cases b
    · simpa [absoluteUses] using v.split.nonemptyLeft
    · simpa [absoluteUses] using v.split.nonemptyRight
  obtain ⟨x,mem⟩ := List.exists_mem_of_ne_nil (absoluteUses d b) (fun h => by simp [h] at positive)
  exact ⟨x,mem⟩

private theorem disjoint (hit : rootLookup A t i = some d) :
    ¬ ReturnForkPartition.Common (absoluteUses d false) (absoluteUses d true) := by
  rintro ⟨_,hx,hy⟩
  obtain ⟨u,hm,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hn,eq⟩ := List.mem_map.mp hy
  have same : v.1 = u.1 := by simpa using eq
  exact (valid hit).separate _ (List.mem_map_of_mem hm) (same ▸ List.mem_map_of_mem hn)

private theorem canonical (hit : rootLookup A t i = some d) (x y : Bool) :
    ReturnForkPartition.Common (absoluteUses d x) (absoluteUses d y) ↔ x = y := by
  have occ (b : Bool) : ReturnForkPartition.Common (absoluteUses d b) (absoluteUses d b) := by
    obtain ⟨site,mem⟩ := inhabited hit b
    exact ⟨site,mem,mem⟩
  cases x <;> cases y
  · exact iff_of_true (occ _) rfl
  · simp [disjoint hit]
  · exact ⟨fun ⟨s,a,b⟩ => False.elim (disjoint hit ⟨s,b,a⟩),by intro h; contradiction⟩
  · exact iff_of_true (occ _) rfl

/-- Exact criterion for ANN at a decoded return. The original physical split and
    branch order agree; no source execution or readback schedule is required. -/
theorem ann_iff (input : Readback.graphInput? (graphOf g) = some t)
    (found : MultiOwnerBodyReturn.fromKey t g k = some f) :
    BindingChoice.select (ReturnPortAgreement.cells f) = some true ↔ SameFork t g f := by
  constructor
  · intro pick
    have fit := (((BindingChoice.select_eq_some_iff _ _).mp pick).2 true).mpr rfl
    exact same_of_diagonal input found fun b => (fit b b).mp (by simp [Patch.supports_ann])
  · rintro ⟨_,d,order,hit,onto,arms⟩
    apply BindingChoice.select_by_occupancy true (fun _ _ => rfl)
    intro i j
    have eq : BindingChoice.binding (ReturnPortAgreement.cells f) i j ↔
        ReturnForkPartition.Common (absoluteUses d (order i)) (absoluteUses d (order j)) := by
      simp [BindingChoice.binding,ReturnPortAgreement.cells,ReturnForkPartition.Common,(arms i).1,(arms j).2]
    rw [eq,canonical hit,Patch.supports_ann,beq_iff_eq]
    rcases orders order onto with ⟨left,right⟩ | ⟨left,right⟩ <;>
      cases i <;> cases j <;> simp [*]

/-- Equivalently, compare the two ordered source-address lists directly on
    each arm. Both lists are recovered from the native return key. -/
theorem ann_iff_equal_sites (input : Readback.graphInput? (graphOf g) = some t)
    (found : MultiOwnerBodyReturn.fromKey t g k = some f) :
    BindingChoice.select (ReturnPortAgreement.cells f) = some true ↔
      ∀ b, AffineReturnPorts.sites f.row b = AffineReturnPorts.sites f.col b := by
  rw [ann_iff input found]
  constructor
  · rintro ⟨_,_,_,_,_,arms⟩ b
    exact (arms b).1.trans (arms b).2.symm
  · intro equal
    obtain ⟨_,_,_,_,hl,_,_,_,row,_⟩ := ReturnSocketGeometry.key_data found
    obtain ⟨id,d,order,one,onto,rs⟩ := ReturnForkPartition.request_origin input hl rfl
    refine ⟨id,d,order,one,onto,fun b => ?_⟩
    have same := (ReturnRequestGroups.reqMarks_sites row b).trans (rs b)
    exact ⟨same,(equal b).symm.trans same⟩

end S8S10.PortOrigin.ReturnForkIdentity
