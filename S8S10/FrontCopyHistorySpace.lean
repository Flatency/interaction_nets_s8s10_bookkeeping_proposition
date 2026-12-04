import S8S10.FrontCopyRows

namespace S8S10.PortOrigin.FrontCopyHistorySpace

open SourceForkRequests (Request lookup)
open GroupedRequestOrigins (History)
open FrontCopyFanHistory (advance history copied born requestAt)
open ResidualRequests (Descriptor)

/-- Indices in a copy entry point into its already constructed suffix.
    The use interval is a side of an initial lexical fork, so no list of
    source addresses needs to be stored in a new entry. -/
inductive Entry where
  | root (fork : Nat)
  | copy (caller object fork : Nat) (side : Bool)
  deriving Repr

def Entry.expand (base : Nat → Option Request) (pool : List History) : Entry → Option History
  | .root i => (base i).map fun q => .source q.owner
  | .copy caller obj i side => do
    let q ← base i
    return .copy (← pool[caller]?) (if side then q.right else q.left) (← pool[obj]?)

def unpack (base : Nat → Option Request) : List Entry → Option (List History)
  | [] => some []
  | e::es => do
    let pool ← unpack base es
    return (← e.expand base pool) :: pool

private def Closed (pool : List History) : Prop :=
  ∀ p uses obj, History.copy p uses obj ∈ pool → p ∈ pool ∧ obj ∈ pool

private theorem object_mem (closed : Closed pool) (mem : inner.owner ∈ pool) :
    Descriptor.objectBase outer inner ∈ pool := by
  cases h : inner.owner with
  | source => simpa [Descriptor.objectBase,History.intervalBase,h] using mem
  | copy p uses obj =>
    have old := h ▸ mem
    simp only [Descriptor.objectBase,h,History.intervalBase]
    split <;> first | exact (closed _ _ _ old).2 | exact old

private def Covers (base : Nat → Option Request) (table : Nat → Option Descriptor) (pool : List History) :=
  ∀ i d, table i = some d → d.owner ∈ pool ∧ ∃ j, base j = some d.base

private theorem copy_entry (hp : p.owner ∈ pool) (hn : p.objectBase n ∈ pool) (baseHit : base i = some p.base)
    (side : Bool) : ∃ e : Entry, e.expand base pool = some (copied p n side).owner := by
  obtain ⟨x,hx⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨y,hy⟩ := List.mem_iff_getElem?.mp hn
  exact ⟨.copy x y i side,by cases side <;> simp [Entry.expand,baseHit,hx,hy,copied,Descriptor.group,Branches.get]⟩

private theorem closed_copy (ok : Closed pool) (hp : p.owner ∈ pool) (hb : p.objectBase n ∈ pool) (s : Bool) :
    Closed ((copied p n s).owner :: pool) := by
  intro x u y mem
  rcases List.mem_cons.mp mem with h|old
  · cases h
    exact ⟨List.mem_cons_of_mem _ hp,List.mem_cons_of_mem _ hb⟩
  · exact ⟨List.mem_cons_of_mem _ (ok _ _ _ old).1,List.mem_cons_of_mem _ (ok _ _ _ old).2⟩

private theorem inherited_or_copied {i : Nat} (hit : advance prior f i = some d) :
    (∃ i x, prior i = some x ∧ x.owner = d.owner ∧ x.base = d.base) ∨
    ∃ p n s, f.action.pairing = some false ∧ prior f.positiveId = some p ∧
      prior f.negativeId = some n ∧ d = copied p n s := by
  unfold advance at hit
  split at hit
  · split at hit <;> first | contradiction | exact .inl ⟨_,_,hit,rfl,rfl⟩
  · split at hit
    · contradiction
    · rename_i comm
      obtain ⟨p,hp,next⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨n,hn,slot⟩ := Option.bind_eq_some_iff.mp next
      unfold born at slot
      split at slot <;> cases slot
      · exact .inr ⟨p,n,false,comm,hp,hn,rfl⟩
      · exact .inr ⟨p,n,true,comm,hp,hn,rfl⟩
      all_goals exact .inl ⟨_,p,hp,rfl,rfl⟩
    · split at hit
      · obtain ⟨d,h,eq⟩ := Option.map_eq_some_iff.mp hit
        cases eq; exact .inl ⟨_,_,h,rfl,rfl⟩
      · split at hit
        · obtain ⟨d,h,eq⟩ := Option.map_eq_some_iff.mp hit
          cases eq; exact .inl ⟨_,_,h,rfl,rfl⟩
        · contradiction

private def count (fs : List Frame) := (fs.filter fun f => f.action.pairing == some false).length

private def roots (base : Nat → Option Request) (ids : List Nat) :=
  ids.filterMap fun i => (base i).map fun _ => Entry.root i
private def owners (base : Nat → Option Request) (ids : List Nat) :=
  ids.filterMap fun i => (base i).map fun q => History.source q.owner

private theorem initial (base : Nat → Option Request) (ids : List Nat) :
    unpack base (roots base ids) = some (owners base ids) := by
  induction ids with
  | nil => rfl
  | cons i ids ih => cases h : base i <;> simp [roots,owners,List.filterMap,h] at ih ⊢ <;>
      simp [unpack,ih,Entry.expand,h]

private theorem pool_exists (base : Nat → Option Request) (ids : List Nat)
    (allRoots : ∀ i q, base i = some q → i ∈ ids) (past : List Frame) :
    ∃ code pool, unpack base code = some pool ∧ Closed pool ∧ Covers base (history base past) pool ∧
      code.length ≤ ids.length + 2 * count past := by
  induction past with
  | nil =>
    refine ⟨roots base ids,owners base ids,initial ..,?_,?_,?_⟩
    · intro p u obj mem
      obtain ⟨i,_,found⟩ := List.mem_filterMap.mp mem
      obtain ⟨q,_,bad⟩ := Option.map_eq_some_iff.mp found
      cases bad
    · intro i d hit
      obtain ⟨q,hq,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      exact ⟨List.mem_filterMap.mpr ⟨i,allRoots _ _ hq,by simp [hq,Descriptor.initial]⟩,i,hq⟩
    · simpa [count,roots] using List.length_filterMap_le (fun i => (base i).map fun _ => Entry.root i) ids
  | cons f past ih =>
    obtain ⟨cs,hs,dec,closed,cover,bound⟩ := ih
    let prior := history base past
    by_cases grid : ∃ p n, f.action.pairing = some false ∧ prior f.positiveId = some p ∧ prior f.negativeId = some n
    · obtain ⟨p,n,comm,hp,hn⟩ := grid
      obtain ⟨lp,j,root⟩ := cover _ _ hp
      obtain ⟨ln,baseN⟩ := cover _ _ hn
      have obj := object_mem (outer := p) closed ln
      obtain ⟨x,hx⟩ := copy_entry lp obj root false
      obtain ⟨y,hy⟩ := copy_entry (List.mem_cons_of_mem (copied p n false).owner lp)
        (List.mem_cons_of_mem _ obj) root true
      refine ⟨y::x::cs,(copied p n true).owner :: (copied p n false).owner :: hs,
        by simp [unpack,dec,hx,hy],closed_copy (closed_copy closed lp obj false)
          (List.mem_cons_of_mem _ lp) (List.mem_cons_of_mem _ obj) true,?_,?_⟩
      · intro i d hit
        rcases inherited_or_copied (prior := prior) (f := f) (i := i) hit with ⟨u,v,old,h1,h2⟩ | ⟨p',n',s,_,h1,h2,rfl⟩
        · obtain ⟨mem,saved⟩ := cover _ _ old
          exact ⟨h1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem),h2 ▸ saved⟩
        · cases Option.some.inj (hp.symm.trans h1)
          cases Option.some.inj (hn.symm.trans h2)
          cases s <;> simp [baseN,copied]
      · simp [count,comm,List.filter] at bound ⊢; omega
    · refine ⟨cs,hs,dec,closed,?_,?_⟩
      · intro i d hit
        rcases inherited_or_copied (prior := prior) (f := f) (i := i) hit with ⟨u,v,old,h1,h2⟩ | ⟨p,n,s,comm,hp,hn,_⟩
        · obtain ⟨mem,saved⟩ := cover _ _ old
          exact ⟨h1 ▸ mem,h2 ▸ saved⟩
        · exact False.elim (grid ⟨p,n,comm,hp,hn⟩)
      · unfold count at bound ⊢
        simp only [List.filter_cons]
        split <;> simp_all <;> omega

/-- A single fixed-arity DAG represents the owners of *all* live requests
    at once. Each copy entry stores three indices and a side. This bounds
    the size of a representation, not equality checks or an allocator. -/
theorem reachable (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    let ids := (compileRoot A t).nodes.filterMap fun (i,a) => if a == .dupNeg then some i else none
    ∃ code pool, unpack (lookup A t) code = some pool ∧
      (∀ n d, requestAt r n = some d → d.owner ∈ pool) ∧
      code.length ≤ ids.length + 2 * (r.past.filter fun f => f.action.pairing == some false).length := by
  intro ids
  have rootsOK (i q) (h : lookup A t i = some q) : i ∈ ids := by
    have mem := (SourceForkRequests.domain A t i).mp (Option.isSome_iff_exists.mpr ⟨q,h⟩)
    exact List.mem_filterMap.mpr ⟨_,mem,rfl⟩
  obtain ⟨code,pool,expanded,_,cover,bound⟩ := pool_exists _ ids rootsOK r.past
  refine ⟨code,pool,expanded,?_,bound⟩
  intro n d hit
  unfold requestAt at hit
  simp only [SourcePlacementRecovery.fork_of_steps closed pre] at hit
  exact (cover _ _ hit).1

end S8S10.PortOrigin.FrontCopyHistorySpace
