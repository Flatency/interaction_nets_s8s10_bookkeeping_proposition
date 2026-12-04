import S8S10.CheckpointPortDescendants
import S8S10.HistoryWireReference

namespace S8S10.PortOrigin.DescendantPortReport

open Development (Mark Marked)
open Source (Addr binderAt)
open FiniteSourceHistory (run initial addresses)
open CheckpointPortDescendants (ancestor edge)
open LampingResidualOrigins (parent wire)
open VariablePortReference (Ports observe? owner)
open HistoryWireReference (table)

/-- Project one actual endpoint wire onto the two earlier dynamic marks.
    Only the variable address is supplied by the enumeration. -/
def sample (s image : Marked) (v : Addr) : Option (Mark × Mark) := do
  let b ← binderAt image.erase v
  return ((← parent s image v).2,(← parent s image b).2)

theorem sample_iff (go : run (initial s.erase) xs = some image) :
    sample s image v = some (x,y) ↔ ∃ b, edge s xs x y v b := by
  constructor
  · intro h
    obtain ⟨b,bound,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a,m⟩,v_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c,n⟩,b_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact ⟨b,a,c,by simp [wire,go,bound,v_,b_,guard]⟩
  · rintro ⟨b,a,c,h⟩
    by_cases bound : binderAt image.erase v = some b
    · cases v_ : parent s image v <;> cases b_ : parent s image b <;>
        simp_all [wire,sample,guard,bind,Option.bind]
    · simp [wire,go,bound,guard,bind,Option.bind] at h

def projected (s image : Marked) := (addresses image).filterMap (sample s image)

theorem mem_projected (go : run (initial s.erase) xs = some image) :
    (x,y) ∈ projected s image ↔ ∃ v b, edge s xs x y v b := by
  constructor
  · rintro h
    obtain ⟨v,_,atV⟩ := List.mem_filterMap.mp h
    exact ⟨v,(sample_iff go).mp atV⟩
  · rintro ⟨v,b,hit⟩
    obtain ⟨_,_,w⟩ := (show edge _ _ _ _ _ _ from hit)
    exact List.mem_filterMap.mpr ⟨v,(LampingResidualOrigins.wire_positions go w).1,(sample_iff go).mpr ⟨b,hit⟩⟩

def value (ws : List (Mark × Mark)) (x : Mark) :=
  (ws.find? (fun p => p.1 == x)).map Prod.snd

theorem value_iff (start : run (initial t) pre = some s) (go : run (initial s.erase) xs = some image) :
    value (projected s image) x = some y ↔ ∃ v b, edge s xs x y v b := by
  constructor
  · intro got
    obtain ⟨⟨m,n⟩,found,rfl⟩ := Option.map_eq_some_iff.mp got
    have eq : m = x := beq_iff_eq.mp (List.find?_some (p := fun p : Mark × Mark => p.1 == x) found)
    exact (mem_projected go).mp (eq ▸ List.mem_of_find?_eq_some found)
  · rintro ⟨v,b,hit⟩
    have mem := (mem_projected go).mpr ⟨v,b,hit⟩
    have ok := List.find?_isSome.mpr (⟨(x,y),mem,by simp⟩ :
      ∃ p ∈ projected s image, (fun p : Mark × Mark => p.1 == x) p = true)
    obtain ⟨⟨m,n⟩,found⟩ := Option.isSome_iff_exists.mp ok
    have eq : m = x := beq_iff_eq.mp (List.find?_some (p := fun p : Mark × Mark => p.1 == x) found)
    obtain ⟨v',b',other⟩ := (mem_projected go).mp (List.mem_of_find?_eq_some found)
    subst m
    have same := Option.some.inj ((CheckpointPortDescendants.old_binding start other).symm.trans
      (CheckpointPortDescendants.old_binding start hit))
    simp [value,found,same]

def read (p : Ports) (s : Marked) (xs : List Addr) : Option FanJointWitness.Cells := do
  let image ← run (initial s.erase) xs
  let f := value (projected s image)
  guard (p.all.all fun x => (f x).isSome)
  return table p f

/-- The test quantifies the complete four arms, even a variable whose
    opposite port is empty. Zero surviving descendants means no report. -/
def Represented (p : Ports) (s : Marked) (xs : List Addr) :=
  ∀ x ∈ p.all, ∃ v b y, edge s xs x y v b

theorem read_iff (ct : t.Closed) (start : run (initial t) pre = some s) (ran : run s xs = some u) :
    read p s xs = some rows ↔ observe? p s = some rows ∧ Represented p s xs := by
  obtain ⟨image,go,_⟩ := CheckpointPortDescendants.replay ran
  let f := value (projected s image)
  have val {x y} : f x = some y ↔ ∃ v b, edge s xs x y v b := value_iff start go
  have domain : (p.all.all fun x => (f x).isSome) = true ↔ Represented p s xs := by
    rw [List.all_eq_true]
    constructor
    · intro h x mem
      obtain ⟨y,got⟩ := Option.isSome_iff_exists.mp (h x mem)
      obtain ⟨v,b,e⟩ := val.mp got
      exact ⟨v,b,y,e⟩
    · intro h x mem
      obtain ⟨v,b,y,e⟩ := h x mem
      exact Option.isSome_iff_exists.mpr ⟨y,val.mpr ⟨v,b,e⟩⟩
  have atStart (ok : Represented p s xs) : observe? p s = some (table p f) := by
    apply (HistoryWireReference.observe_iff ct start).mpr
    refine ⟨f,fun x mem => ?_,rfl⟩
    obtain ⟨v,b,y,e⟩ := ok x mem
    obtain ⟨hist,real,name,owner_⟩ := (HistoryWireReference.edge_iff ct start).mpr
      (CheckpointPortDescendants.old_binding start e)
    exact ⟨hist,y,real,name,owner_,val.mpr ⟨v,b,e⟩⟩
  simp only [read,go]
  change ((guard ((p.all.all fun x => (f x).isSome) = true) : Option Unit).bind (fun _ => some (table p f))) = some rows ↔ _
  by_cases ok : Represented p s xs
  · simp [domain.mpr ok,ok,atStart ok,guard]
  · have flag : (p.all.all fun x => (f x).isSome) = false := Bool.eq_false_iff.mpr (fun h => ok (domain.mp h))
    simp [flag,ok,guard,failure,Option.bind]

/-- Taking no extra steps always recovers every already defined port. -/
theorem immediate (ct : t.Closed) (start : run (initial t) pre = some s) :
    read p s [] = some rows ↔ observe? p s = some rows := by
  rw [read_iff ct start (show run s [] = some s from rfl)]
  refine ⟨And.left,fun known => ⟨known,fun x hx => ?_⟩⟩
  obtain ⟨y,own⟩ := Option.isSome_iff_exists.mp ((VariablePortReference.observed known).1 x hx)
  obtain ⟨v,b,atV,atB,bound⟩ := (VariablePortReference.owner_iff start).mp own
  obtain ⟨body,q,split_,host,var_⟩ := LexicalSubterm.binder_iff.mp bound
  have vAt : Source.subtermAt s.erase v = some (.var (q.count .body)) := by
    rw [split_,LampingProjection.descend host]; exact var_
  exact ⟨v,b,y,v,b,by simp [wire,run,FiniteSourceHistory.initial_erase,bound,guard,parent,
    LampingResidualOrigins.initial_origin vAt,LampingResidualOrigins.initial_origin host,atV,atB]⟩

/-- Permuting complete developments from the checkpoint preserves the whole
    result, including failure caused by loss of every descendant on an arm. -/
theorem permuted (ct : t.Closed) (start : run (initial t) pre = some s)
    {l r : Lamping.Lambda.ParallelHistory (LampingProjection.encode s.erase) dst}
    (perm : Lamping.Lambda.PermEq l r) :
    read p s (l.derivation.paths.map LampingProjection.address) =
      read p s (r.derivation.paths.map LampingProjection.address) := by
  obtain ⟨u,one,_⟩ := LampingProjection.replay_history (s := s) l.derivation.valid rfl
  obtain ⟨z,two,_⟩ := LampingProjection.replay_history (s := s) r.derivation.valid rfl
  apply Option.ext
  intro rows
  rw [read_iff ct start one,read_iff ct start two]
  simp only [Represented,CheckpointPortDescendants.permuted perm]

end S8S10.PortOrigin.DescendantPortReport
