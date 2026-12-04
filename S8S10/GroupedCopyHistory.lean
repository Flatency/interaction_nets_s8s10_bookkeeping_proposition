import S8S10.GroupedRequestOrigins
import S8S10.BinderUsePartition

namespace S8S10.PortOrigin.GroupedRequestOrigins

open Source (Addr)
open Development (Mark)
open Compiler.BinderUsePartition (Tree)

theorem through_child (q : Request) (i : Bool) (base : History) :
    q.through i (.copy q.owner q.segment base) = .copy q.owner (q.uses.get i) base := by
  simp [Request.through,Request.copyBase,History.intervalBase]

theorem through_independent (q : Request) (i : Bool) {owner base : History} {sites : List Addr}
    (different : owner ≠ q.owner ∨ sites ≠ q.segment) :
    q.through i (.copy owner sites base) = .copy q.owner (q.uses.get i) (.copy owner sites base) := by
  rcases different with h | h <;> simp [Request.through,Request.copyBase,History.intervalBase,h]

private theorem split_flatMap (xs : List α) (f g : α → List β) :
    (xs.flatMap (fun x => f x ++ g x)).Perm (xs.flatMap f ++ xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    exact ((ih.append_left (g x)).append_left (f x)).trans
      ((List.perm_append_comm_assoc (g x) (xs.flatMap f) (xs.flatMap g)).append_left (f x))

/-- Partitioning a group retains exactly its multiset of source marks,
    including when the binder or the argument already denotes multiple copies. -/
theorem child_partition (q : Request) (base : History) :
    let parent := History.copy q.owner q.segment base
    parent.marks.Perm ((q.through false parent).marks ++ (q.through true parent).marks) := by
  dsimp only
  rw [through_child,through_child]
  let part := fun (o : Mark) (uses : List Addr) =>
    uses.flatMap (fun path => base.marks.map (Lineage.inserted ⟨path,o.copies⟩))
  change (q.owner.marks.flatMap (fun o => part o (q.uses.first ++ q.uses.second))).Perm
    (q.owner.marks.flatMap (fun o => part o q.uses.first) ++ q.owner.marks.flatMap (fun o => part o q.uses.second))
  simpa only [part,List.flatMap_append] using
    split_flatMap q.owner.marks (fun o => part o q.uses.first) (fun o => part o q.uses.second)

/-- Convert the most recent grouped substitution into ports of the existing
    finite-window source reader. In each port the object is the base *before*
    that substitution; a child split therefore spends its use address once. -/
def History.appliedPorts (side : LamSide) : History → List Lineage.Port
  | .source _ => []
  | .copy owner paths base =>
    owner.marks.flatMap fun o => paths.flatMap fun use =>
      base.marks.map (fun m => ⟨m,side,⟨use,o.copies⟩⟩)

def Label.ports (lab : Option Label) (branch : Bool) : Option (List Lineage.Port) := do
  let .front q (some (object,side)) ← lab | none
  return (q.through branch object).appliedPorts side

theorem applied_marks (owner base : History) (sites : List Addr) (side : LamSide) :
    ((History.copy owner sites base).appliedPorts side).map (fun p => Lineage.inserted p.request p.target) =
      (History.copy owner sites base).marks := by
  simp [History.appliedPorts,History.marks,List.map_flatMap,List.map_map,Function.comp_def]
  rfl

private def lamPatch := (nativeRhs false .lam .dupNeg).getD default
private def commPatch := (nativeRhs false .dupPos .dupNeg).getD default

theorem lam_birth (q : Request) (h : History) (i : Bool) (side : LamSide) :
    localNewborn .lam .dupNeg (some (.syntax h)) (some (.fork q)) lamPatch i.toNat =
      some (.syntax (q.through i h)) ∧
    localNewborn .lam .dupNeg (some (.syntax h)) (some (.fork q)) lamPatch
      (if side = .binder then 2 else 3) = some (.front q (some (h,side))) := by
  cases i <;> cases side <;> exact ⟨rfl,rfl⟩

theorem comm_birth (q inner : Request) (anchor : Option (History × LamSide)) (i : Bool) :
    localNewborn .dupPos .dupNeg (some (.front q anchor)) (some (.fork inner)) commPatch i.toNat =
      some (.fork {inner with owner := q.through i inner.owner}) ∧
    localNewborn .dupPos .dupNeg (some (.front q anchor)) (some (.fork inner)) commPatch (2+i.toNat) =
      some (.front q none) := by
  cases i <;> exact ⟨rfl,rfl⟩

/-- For a fork selected from the compiler's tree, encode the whole groups
    on its two physical output slots. The right group's first source use
    is the cut identifier already computed by the compiler. -/
def treeRequest (site : α → Addr) (owner : History) (l r : Tree α) : Option Request := do
  let cut ← r.uses.head?
  return ⟨owner,site cut,⟨l.uses.map site,r.uses.map site⟩⟩

/-- Repeated actual copies of a lambda along one finite path of its request
    tree. Extract the copy record from each LAM × DUP− local RHS. -/
def descend (site : α → Addr) (owner : History) (t : Tree α) (record : History) :
    List Bool → Option (Tree α × History)
  | [] => some (t,record)
  | b :: more => do
    let .fork _ l r := t | none
    let req ← treeRequest site owner l r
    let .syntax next ← localNewborn .lam .dupNeg (some (.syntax record)) (some (.fork req)) lamPatch b.toNat | none
    descend site owner (if b then r else l) next more

def subtreeOn (t : Tree α) : List Bool → Option (Tree α)
  | [] => some t
  | b :: bs => match t with
    | .fork _ l r => subtreeOn (if b then r else l) bs
    | _ => none

/-- Every existing path in a balanced compiler tree can be followed. The
    rightmost expression is computed without inspecting machine records. -/
theorem descend_path (site : α → Addr) (owner base : History) (path : List Bool)
    (t : Tree α) (balanced : t.Balanced) :
    descend site owner t (.copy owner (t.uses.map site) base) path =
      (subtreeOn t path).map (fun u => (u,.copy owner (u.uses.map site) base)) := by
  induction path generalizing t with
  | nil => rfl
  | cons b tail ih =>
    cases t with
    | erase | leaf => rfl
    | fork id l r =>
      cases hr : r.uses.head? with
      | none =>
        have h := balanced.2.1
        simp [List.head?_eq_none_iff.mp hr] at h
      | some cut =>
        let q : Request := ⟨owner,site cut,⟨l.uses.map site,r.uses.map site⟩⟩
        have rq : treeRequest site owner l r = some q := by simp [treeRequest,hr,q]
        have seg : (Tree.fork id l r).uses.map site = q.segment := by simp [Tree.uses,q,Request.segment]
        simp only [descend,subtreeOn,rq,seg]
        change (do
          let .syntax next ← localNewborn .lam .dupNeg (some (.syntax (.copy owner q.segment base)))
            (some (.fork q)) lamPatch b.toNat | none
          descend site owner (if b then r else l) next tail) = _
        rw [(lam_birth q (.copy owner q.segment base) b .body).1]
        change descend site owner (if b then r else l) (q.through b (.copy q.owner q.segment base)) tail = _
        rw [through_child]
        cases b with
        | false => exact ih l balanced.2.2.2.1
        | true => exact ih r balanced.2.2.2.2

theorem descend_exact (site : α → Addr) (owner base : History) (path : List Bool)
    {t u : Tree α} {out : History}
    (hit : descend site owner t (.copy owner (t.uses.map site) base) path = some (u,out)) :
    out = .copy owner (u.uses.map site) base := by
  induction path generalizing t with
  | nil =>
    cases hit
    rfl
  | cons b tail ih =>
    cases t with
    | erase => cases hit
    | leaf => cases hit
    | fork id l r =>
      cases hr : r.uses.head? with
      | none => simp [descend,treeRequest,hr] at hit
      | some cut =>
        let req : Request := ⟨owner,site cut,⟨l.uses.map site,r.uses.map site⟩⟩
        let obj := History.copy owner ((Tree.fork id l r).uses.map site) base
        have route := (lam_birth req obj b .body).1
        have eq : obj = .copy req.owner req.segment base := by simp [obj,req,Request.segment,Tree.uses]
        have move : req.through b obj = .copy owner ((if b then r else l).uses.map site) base := by
          rw [eq,through_child]; cases b <;> rfl
        have rq : treeRequest site owner l r = some req := by simp [treeRequest,hr,req]
        simp only [descend,rq] at hit
        change (do
          let .syntax next ← localNewborn .lam .dupNeg (some (.syntax obj)) (some (.fork req)) lamPatch b.toNat | none
          descend site owner (if b then r else l) next tail) = some (u,out) at hit
        rw [route,move] at hit
        exact ih hit

end S8S10.PortOrigin.GroupedRequestOrigins
