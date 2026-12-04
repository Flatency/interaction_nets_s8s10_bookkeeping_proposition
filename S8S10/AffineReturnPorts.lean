import S8S10.AffineOccurrenceTransport
import S8S10.CombinedBodyReturn

namespace S8S10.PortOrigin.AffineReturnPorts

open Source (Addr subtermAt)
open Development (Mark Marked)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial run step)
open RepeatedLocalHistory (subtree)
open AffineOccurrenceTransport (affine where? residual?)
open BodyReturnDomain (Focus)
open VariablePortReference (Ports owner)

/-- The total value is used to form lists. The window below checks actual
    variable occurrences on every arm; missing positions cannot pass. -/
def name (s : Marked) (a : Addr) := (residual? s a).getD ⟨a,[]⟩

theorem origin (s : Marked) (a : Addr) : (name s a).origin = a := by
  cases h : residual? s a with
  | none => simp [name,h]
  | some m => simpa [name,h] using (AffineOccurrenceTransport.residual_sound h).1

theorem named (ran : run (initial t) xs = some s) (ok : affine t xs = true) (loc : markAt s p = some x) :
    name s x.origin = x := by
  simp [name,(AffineOccurrenceTransport.residual_iff ran ok).mpr ⟨rfl,p,loc⟩]

def sites (r : SourceSocketPins.Request) (i : Bool) := (r.uses.get i).map Mark.origin
def sourceLeaves (f : Focus) := (BodyReturnPorts.leaves f.body).map fun q => f.owner.origin ++ .body :: q
def allUses (f : Focus) := sites f.row false ++ sites f.row true ++ sites f.col false ++ sites f.col true
def wireVar (s : Marked) (use leaf : Addr) := Lineage.inserted (name s use) (name s leaf)
def arm (f : Focus) (s : Marked) (r : SourceSocketPins.Request) (i : Bool) :=
  (sites r i).flatMap fun use => (sourceLeaves f).map (wireVar s use)
def ports (f : Focus) (s : Marked) : Ports :=
  ⟨⟨arm f s f.row false,arm f s f.row true⟩,⟨arm f s f.col false,arm f s f.col true⟩⟩

theorem var_inj : wireVar s a l = wireVar s b k ↔ a = b ∧ l = k := by
  constructor
  · intro h
    have eq : l = k := by simpa [wireVar,Lineage.inserted,origin] using congrArg Mark.origin h
    subst k
    have users := (CopiedSourceBinder.inserted_injective ..).mp h
    exact ⟨by simpa only [origin] using congrArg Mark.origin users,rfl⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem arm_mem : x ∈ arm f s r i ↔ ∃ a ∈ sites r i, ∃ l ∈ sourceLeaves f, wireVar s a l = x := by
  simp [arm]

theorem cell_contains : (ports f s).contains i j x ↔
    ∃ a ∈ sites f.row i, a ∈ sites f.col j ∧ ∃ l ∈ sourceLeaves f, wireVar s a l = x := by
  have atRow : (ports f s).positive.get i = arm f s f.row i := by cases i <;> rfl
  have atCol : (ports f s).negative.get j = arm f s f.col j := by cases j <;> rfl
  simp only [VariablePortReference.Ports.contains,atRow,atCol,arm_mem]
  constructor
  · rintro ⟨⟨a,ri,l,li,rfl⟩,b,cj,k,hk,eq⟩
    obtain ⟨rfl,rfl⟩ := var_inj.mp eq
    exact ⟨_,ri,cj,_,li,rfl⟩
  · rintro ⟨a,ri,cj,l,li,rfl⟩
    exact ⟨⟨_,ri,_,li,rfl⟩,_,cj,_,li,rfl⟩

def raw (r : SourceSocketPins.Request) := r.caller.copies.isEmpty &&
  (r.uses.first ++ r.uses.second).all (fun m => m.copies.isEmpty)

def leaves : Marked → List Mark
  | .var m _ => [m]
  | .lam _ b => leaves b
  | .app _ f x => leaves f ++ leaves x

theorem leaf_iff {s : Marked} : x ∈ leaves s ↔ VariableCopyBirth.Var s x := by
  induction s with
  | var => simp [leaves,VariableCopyBirth.Var,eq_comm]
  | lam _ _ ih => exact ih
  | app m f x ih ij => simp [leaves,VariableCopyBirth.Var,ih,ij]

/-- Bidirectional membership also checks for foreign leaves in the copied
    subtree. Indices can change when a beta removes an intervening binder. -/
def covers (f : Focus) (s obj : Marked) : Bool :=
  let wanted := (sourceLeaves f).map (name s)
  wanted.all (fun v => v ∈ leaves obj) && (leaves obj).all (fun v => v ∈ wanted)

structure Window (f : Focus) (s u : Marked) where
  cut : Addr
  host : Addr
  callerBody : Marked
  arg : Marked
  objectBody : Marked
  app : Mark
  redex : subtree s cut = some (.app app (.lam (name s f.row.caller.origin) callerBody) arg)
  fire : step s cut = some u
  obj : subtree arg host = some (.lam (name s f.owner.origin) objectBody)
  returned : ∃ l r, objectBody = .app (name s (f.owner.origin ++ [.body])) l r
  boundUses : ∀ a ∈ allUses f, ∃ q, subtermAt callerBody.erase q = some (.var (q.count .body)) ∧
    markAt callerBody q = some (name s a)
  vars : covers f s objectBody = true

def expose (f : Focus) (s : Marked) : Option (Addr × Marked) := do
  guard (raw f.row && raw f.col && f.owner.copies.isEmpty && f.row.caller == f.col.caller)
  let caller ← where? s f.row.caller.origin
  let object ← where? s f.owner.origin
  let cut := caller.dropLast
  let host := object.drop (cut.length+1)
  let .app _ (.lam m b) arg ← subtree s cut | none
  let .lam o (.app root l r) ← subtree arg host | none
  guard (m == name s f.row.caller.origin && o == name s f.owner.origin && root == name s (f.owner.origin ++ [.body]) &&
    covers f s (.app root l r) && (allUses f).all (fun a => (DynamicBinderPorts.findUse b (name s a)).isSome))
  return (cut,← step s cut)

theorem exposed (hit : expose f s = some (c,u)) : ∃ w : Window f s u, w.cut = c := by
  unfold expose at hit
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨p,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨red,atRed,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i app m b arg
  obtain ⟨object,atObj,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i o root l r
  obtain ⟨_,test,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,fire,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  have checked {flag : Bool} {z : Unit} (hh : (guard (flag = true) : Option Unit) = some z) : flag = true := by
    cases flag <;> simp_all [guard]
  have ok := checked test
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hm,ho⟩,hr⟩,cov⟩,us⟩ := ok
  subst m o root
  refine ⟨⟨_,_,_,_,_,_,atRed,fire,atObj,⟨_,_,rfl⟩,?_,cov⟩,rfl⟩
  intro a inA
  obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp us _ inA)
  exact ⟨p,(DynamicBinderPorts.found_use found).2,(DynamicBinderPorts.found_use found).1⟩

theorem Window.exact_leaves (w : Window f s u) :
    VariableCopyBirth.Var w.objectBody x ↔ ∃ l ∈ sourceLeaves f, name s l = x := by
  obtain ⟨old,cur⟩ := Bool.and_eq_true_iff.mp w.vars
  rw [← leaf_iff,← List.mem_map]
  exact ⟨fun h => of_decide_eq_true (List.all_eq_true.mp cur _ h),
    fun h => of_decide_eq_true (List.all_eq_true.mp old _ h)⟩

theorem Window.birth (w : Window f s u) (use : a ∈ allUses f) (leaf : l ∈ sourceLeaves f) :
    VariableCopyBirth.From s w.cut (name s a) (name s l) := by
  obtain ⟨p,selected,atM⟩ := w.boundUses a use
  obtain ⟨q,n,atL,term⟩ := VariableCopyBirth.var_iff.mp (w.exact_leaves.mpr ⟨l,leaf,rfl⟩)
  have obj : subtermAt w.arg.erase w.host = some (.lam w.objectBody.erase) := by
    rw [CompiledIdentityWindows.erased_subtree,w.obj]; rfl
  exact ⟨_,_,_,_,p,w.host ++ .body :: q,n,w.redex,selected,atM,(DynamicBinderPorts.under w.obj _).trans atL,
    (LampingProjection.descend obj (.body :: q)).trans term⟩

/-- Read the binder on the original source, locate its residual on the
    affine prefix, then account for the (possibly nonlinear) actual copy. -/
theorem Window.wire (w : Window f s u) (ct : t.Closed) (ran : run (initial t) xs = some s)
    (ok : affine t xs = true) (use : a ∈ allUses f) (leaf : l ∈ sourceLeaves f) :
    owner u (wireVar s a l) = ((Source.binderAt t l).bind (residual? s)).map (SourceCopyOwner.copiedOwner (name s a)) ∧
      (owner u (wireVar s a l)).isSome = true := by
  have born := w.birth use leaf
  have var_ := VariableCopyBirth.parent_var born
  obtain ⟨hist,real,eq⟩ := SourceVariableHistory.complete ran var_
  obtain ⟨b,_,edge⟩ := real.sound ct
  rw [eq] at edge
  have old := AffineOccurrenceTransport.binding ct ran ok var_
  rw [origin,edge] at old
  obtain ⟨_,_,_,_,_,_,_,redex,used,atM,atL,_⟩ := born
  have next := SourceCopyOwner.at_beta ran w.fire redex used atM atL edge
  simp only [wireVar,next,← old,Option.map_some,Option.isSome_some,and_self]

end S8S10.PortOrigin.AffineReturnPorts
