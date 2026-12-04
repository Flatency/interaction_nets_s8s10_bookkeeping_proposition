import S8S10.LampingWirePreimages
import S8S10.VariablePortReference

namespace S8S10.PortOrigin.CheckpointPortDescendants

open Source (Addr binderAt)
open Development (Mark Marked)
open FiniteSourceHistory (initial run addresses)
open RepeatedSource (markAt)
open LampingResidualOrigins (wire parent)
open LampingProjection (encode direction address)

/-- Restart the position labels at a reachable snapshot while retaining the
    actual copy marks in the snapshot. Later steps may be nonlinear. -/
theorem replay (ran : run s xs = some u) :
    ∃ image, run (initial s.erase) xs = some image ∧ image.erase = u.erase := by
  obtain ⟨h,paths⟩ := LampingProjection.history_of_run ran
  obtain ⟨image,fired,er⟩ := LampingProjection.replay_history (s := initial s.erase) h.derivation.valid
    (congrArg encode (FiniteSourceHistory.initial_erase _))
  have back (p : Addr) : address (p.map direction) = p := by
    induction p with
    | nil => rfl
    | cons d p ih => cases d <;> exact congrArg (_ :: ·) ih
  exact ⟨image,by simpa [paths,List.map_map,Function.comp_def,back] using fired,
    LampingProjection.encode_injective er⟩

def ancestor (s : Marked) (xs : List Addr) (p : Addr) : Option Mark := do
  let image ← run (initial s.erase) xs
  return (← parent s image p).2

/-- A member is a *current wire*, with each of its two checkpoint
    occurrences identified independently. -/
def edge (s : Marked) (xs : List Addr) (x y : Mark) (v b : Addr) : Prop :=
  ∃ a c, wire s xs v b = some ((a,x),(c,y))

private theorem records (h : parent s image p = some (a,x)) : markAt s a = some x := by
  obtain ⟨q,_,tail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,atM,last_⟩ := Option.bind_eq_some_iff.mp tail
  cases last_
  exact atM

theorem edge_iff (ran : run s xs = some u) :
    edge s xs x y v b ↔ binderAt u.erase v = some b ∧ ancestor s xs v = some x ∧ ancestor s xs b = some y := by
  obtain ⟨image,go,eq⟩ := replay ran
  by_cases bound : binderAt u.erase v = some b
  · cases atV : parent s image v with
    | none => simp [edge,wire,ancestor,go,eq,bound,atV,guard,bind,Option.bind]
    | some av =>
      rcases av with ⟨a,m⟩
      cases atB : parent s image b with
      | none => simp [edge,wire,ancestor,go,eq,bound,atV,atB,guard,bind,Option.bind]
      | some ab =>
        rcases ab with ⟨c,n⟩
        simp [edge,wire,ancestor,go,eq,bound,atV,atB,guard]
  · simp [edge,wire,go,eq,bound,guard,bind,Option.bind]

theorem old_binding (start : run (initial t) pre = some s) (hit : edge s xs x y v b) :
    VariablePortReference.owner s x = some y := by
  obtain ⟨a,c,read⟩ := hit
  have old := LampingWirePreimages.wire_binds read
  unfold wire at read
  obtain ⟨image,_,h⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ax,var,tail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cy,lam,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  exact (VariablePortReference.owner_iff start).mpr ⟨a,c,records var,records lam,old⟩

/-- Every present lexical wire has a pair of ancestors. No earlier
    coverage promise and no normalization assumption occur here. -/
theorem total (ran : run s xs = some u) (bound : binderAt u.erase v = some b) :
    ∃ x y, edge s xs x y v b := by
  obtain ⟨hist,paths⟩ := LampingProjection.history_of_run ran
  obtain ⟨z,labels,end_⟩ := Lamping.Lambda.Labelled.lift_history hist.derivation.valid _
    (Lamping.Lambda.Labelled.erase_initLabels _)
  obtain ⟨⟨a,x⟩,⟨c,y⟩,edge_,_⟩ := LampingWirePreimages.trace_wire (s := s) labels
    (Lamping.Lambda.Labelled.erase_initLabels _) end_ bound
  have back (p : Addr) : address (p.map direction) = p := by
    induction p with
    | nil => rfl
    | cons d p ih => cases d <;> exact congrArg (_ :: ·) ih
  exact ⟨x,y,a,c,by simpa [paths,List.map_map,Function.comp_def,back] using edge_⟩

/-- Once a dynamic variable has been selected by a port, looking up its
    checkpoint owner is enough to identify the ancestor of its current
    binder. The binder can have several descendants. -/
theorem selected (start : run (initial t) pre = some s) (ran : run s xs = some u)
    (bound : binderAt u.erase v = some b) (which : ancestor s xs v = some x) :
    edge s xs x y v b ↔ VariablePortReference.owner s x = some y := by
  refine ⟨old_binding start,fun known => ?_⟩
  obtain ⟨x',y',found⟩ := total ran bound
  cases Option.some.inj (((edge_iff ran).mp found).2.1.symm.trans which)
  cases Option.some.inj ((old_binding start found).symm.trans known)
  exact found

def entries (s : Marked) (xs : List Addr) (x y : Mark) : Option (List (Addr × Addr)) := do
  let image ← run (initial s.erase) xs
  return (addresses image).filterMap fun v => do
    let b ← binderAt image.erase v
    let var ← parent s image v
    let lam ← parent s image b
    guard (var.2 == x && lam.2 == y)
    return (v,b)

theorem entries_iff (read : entries s xs x y = some rows) :
    (v,b) ∈ rows ↔ edge s xs x y v b := by
  unfold entries at read
  obtain ⟨image,ran,eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  constructor
  · intro mem
    obtain ⟨p,_,hit⟩ := List.mem_filterMap.mp mem
    obtain ⟨q,bound,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨a,m⟩,var,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c,n⟩,lam,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    have good : (m == x && n == y) = true := by
      by_cases flag : (m == x && n == y) = true
      · exact flag
      · simp [flag,guard] at pass
    obtain ⟨rfl,rfl⟩ := (show m = x ∧ n = y by simpa using good)
    exact ⟨a,c,by simp [wire,ran,bound,var,lam,guard]⟩
  · rintro ⟨a,c,hit⟩
    have mem := (LampingResidualOrigins.wire_positions ran hit).1
    refine List.mem_filterMap.mpr ⟨v,mem,?_⟩
    by_cases bound : binderAt image.erase v = some b
    · cases var : parent s image v <;> cases lam : parent s image b <;>
        simp_all [wire,guard,bind,Option.bind]
    · simp [wire,ran,bound,guard,bind,Option.bind] at hit

theorem permuted {l r : Lamping.Lambda.ParallelHistory (encode s.erase) dst} (perm : Lamping.Lambda.PermEq l r) :
    edge s (l.derivation.paths.map address) = edge s (r.derivation.paths.map address) := by
  funext x y v b
  simp only [edge,LampingResidualOrigins.wire_permutation perm]

end S8S10.PortOrigin.CheckpointPortDescendants
