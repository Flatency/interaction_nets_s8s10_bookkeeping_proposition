import S8S10.VariablePortCopyCells

namespace S8S10.PortOrigin.SourceSocketPins
open Development (Mark)
structure Request where
  caller : Mark
  uses : Branches (List Mark)

end S8S10.PortOrigin.SourceSocketPins

namespace S8S10.PortOrigin.BodyReturnPorts
open Source (Addr subtermAt)
open Development (Mark)
/-- All variable leaves, relative to the root of a syntactic body.
    Under a lambda, a nested binder still has its ordinary de Bruijn index. -/
def leaves : Term → List Addr
  | .var _ => [[]]
  | .lam b => (leaves b).map (.body :: ·)
  | .app f a => (leaves f).map (.fn :: ·) ++ (leaves a).map (.arg :: ·)

theorem mem_leaves (body : Term) (p : Addr) :
    p ∈ leaves body ↔ ∃ k, subtermAt body p = some (.var k) := by
  induction body generalizing p with
  | var k => cases p with
    | nil => simp [leaves,subtermAt]
    | cons dir rest => cases dir <;> simp [leaves,subtermAt]
  | lam b ih => cases p with
    | nil => simp [leaves,subtermAt]
    | cons dir rest => cases dir <;> simp [leaves,subtermAt,ih]
  | app f a hf ha => cases p with
    | nil => simp [leaves,subtermAt]
    | cons dir rest => cases dir <;> simp [leaves,subtermAt,hf,ha]

def singleBinder (body : Term) : Bool :=
  (leaves body).all fun p => subtermAt body p == some (.var (p.count .body))

/-- Every variable represented at this socket has this owner. In
    particular a locally shadowed variable rejects this interpretation. -/
theorem owner_of_leaf (owns : singleBinder body = true) (atLam : subtermAt t owner = some (.lam body))
    (use : subtermAt body p = some (.var n)) : Source.binderAt t (owner ++ .body :: p) = some owner :=
  Source.binderAt_of_body_index atLam (beq_iff_eq.mp (List.all_eq_true.mp owns p ((mem_leaves ..).mpr ⟨n,use⟩)))

def leafMark (binder : Mark) (p : Addr) : Mark := ⟨binder.origin ++ .body :: p,binder.copies⟩

end S8S10.PortOrigin.BodyReturnPorts

namespace S8S10.PortOrigin.BodyReturnDomain
open Development (Mark)
/-- Source data identified before enumerating any four-port table. -/
structure Focus where
  row : SourceSocketPins.Request
  col : SourceSocketPins.Request
  owner : Mark
  body : Term

end S8S10.PortOrigin.BodyReturnDomain

namespace S8S10.PortOrigin.MultiOwnerBodyReturn
open Development (Mark)
open Source (Addr subtermAt)
open BodyReturnDomain (Focus)
open VariablePortReference (Ports)
def arm (f : Focus) (request : SourceSocketPins.Request) (b : Bool) : List Mark :=
  (request.uses.get b).flatMap fun use => (BodyReturnPorts.leaves f.body).map fun path =>
    Lineage.inserted use (BodyReturnPorts.leafMark f.owner path)

theorem mem_arm : v ∈ arm f request b ↔
    ∃ use path n, use ∈ request.uses.get b ∧ subtermAt f.body path = some (.var n) ∧
      v = Lineage.inserted use (BodyReturnPorts.leafMark f.owner path) := by
  simp only [arm,List.mem_flatMap,List.mem_map,BodyReturnPorts.mem_leaves]
  constructor
  · rintro ⟨use,hu,path,⟨n,hn⟩,rfl⟩
    exact ⟨use,path,n,hu,hn,rfl⟩
  · rintro ⟨use,path,n,hu,hn,rfl⟩
    exact ⟨use,hu,path,⟨n,hn⟩,rfl⟩

def ports (f : Focus) : Ports :=
  ⟨⟨arm f f.row false,arm f f.row true⟩,⟨arm f f.col false,arm f f.col true⟩⟩

open Development (Marked)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)

def uses (r : SourceSocketPins.Request) := r.uses.first ++ r.uses.second

/-- Certificate for this body-return interpretation. All checks on node marks
    and variable addresses are on the input side of an actual source beta. -/
structure Window (f : Focus) (s u : Marked) where
  cut : Addr
  host : Addr
  usePath : Mark → Addr
  app : Mark
  callerBody : Marked
  arg : Marked
  objectBody : Marked
  step : FiniteSourceHistory.step s cut = some u
  redex : subtree s cut = some (.app app (.lam f.row.caller callerBody) arg)
  caller : f.col.caller = f.row.caller
  object : subtree arg host = some (.lam f.owner objectBody)
  shape : objectBody.erase = f.body
  leaves : ((BodyReturnPorts.leaves f.body).all fun p =>
    markAt objectBody p == some (BodyReturnPorts.leafMark f.owner p)) = true
  boundUses : ((uses f.row ++ uses f.col).all fun m =>
    subtermAt callerBody.erase (usePath m) == some (.var ((usePath m).count .body)) &&
    markAt callerBody (usePath m) == some m) = true

private theorem in_uses (h : m ∈ r.uses.get i) : m ∈ uses r := by
  cases i <;> simp_all [uses,Branches.get]

theorem Window.copied_leaf (w : Window f s u) (ur : m ∈ uses f.row ++ uses f.col)
    (leaf : subtermAt w.objectBody.erase p = some (.var n)) :
    markAt u (w.cut ++ (w.usePath m ++ (w.host ++ .body :: p))) =
      some (Lineage.inserted m (BodyReturnPorts.leafMark f.owner p)) := by
  have use := List.all_eq_true.mp w.boundUses m ur
  simp only [Bool.and_eq_true,beq_iff_eq] at use
  have atLeaf := beq_iff_eq.mp (List.all_eq_true.mp w.leaves p
    ((BodyReturnPorts.mem_leaves ..).mpr ⟨n,w.shape ▸ leaf⟩))
  have oldLeaf : markAt w.arg (w.host ++ .body :: p) = some (BodyReturnPorts.leafMark f.owner p) :=
    (DynamicBinderPorts.under w.object _).trans atLeaf
  have born := RepeatedLocalHistory.subtree_after_step w.step
  simp only [RepeatedLocalHistory.contractumAt,w.redex] at born
  rw [DynamicBinderPorts.under (b := Development.inst w.callerBody w.arg) born,
    Development.mark_after_inst _ _ _ _ m use.1 use.2,oldLeaf]
  rfl

/-- Exact occurrence domain of an arm, read independently from the contractum.
    Every variable leaf at every substituted use is included in both directions. -/
theorem Window.arm_iff (w : Window f s u) (side : r = f.row ∨ r = f.col) :
    x ∈ arm f r i ↔ ∃ m p n, m ∈ r.uses.get i ∧ subtermAt w.objectBody.erase p = some (.var n) ∧
      markAt u (w.cut ++ (w.usePath m ++ (w.host ++ .body :: p))) = some x := by
  have inside {m} (h : m ∈ r.uses.get i) : m ∈ uses f.row ++ uses f.col := by
    rcases side with rfl | rfl
    · exact List.mem_append_left _ (in_uses h)
    · exact List.mem_append_right _ (in_uses h)
  rw [mem_arm]
  constructor
  · rintro ⟨m,p,n,hm,leaf,rfl⟩
    rw [← w.shape] at leaf
    exact ⟨m,p,n,hm,leaf,w.copied_leaf (inside hm) leaf⟩
  · rintro ⟨m,p,n,hm,leaf,atX⟩
    exact ⟨m,p,n,hm,w.shape ▸ leaf,Option.some.inj (atX.symm.trans (w.copied_leaf (inside hm) leaf))⟩

/-- Justification of a domain at one genuine copy event, independent of
    the subsequent finite source history used for reading its still-live marks. -/
def HasWindow (t : Term) (f : Focus) : Prop :=
  ∃ ps s u, FiniteSourceHistory.run (FiniteSourceHistory.initial t) ps = some s ∧ Nonempty (Window f s u)

end S8S10.PortOrigin.MultiOwnerBodyReturn
