import S8S10.GroupedStackOrder

namespace S8S10.PortOrigin.SourceForkRequests

open Source (Addr)
open Compiler.CompiledForks (Origin Valid rootLookup)

/-- All four fields are addresses in the original syntax. A cut is named
    by its first right-hand use, including at an interior fork. -/
structure Request where
  owner : Addr
  cut : Addr
  left : List Addr
  right : List Addr
  deriving DecidableEq, Repr

def absolute (d : Origin) (sites : List (Addr × Endpoint)) : List Addr :=
  sites.map (fun u => d.owner ++ .body :: u.1)

def fromOrigin (d : Origin) : Option Request :=
  d.right.uses.head?.map fun h =>
    ⟨d.owner,d.owner ++ .body :: h.1,absolute d d.left.uses,absolute d d.right.uses⟩

def lookup (A : Placement) (t : Term) (n : Nat) : Option Request :=
  (rootLookup A t n).bind fromOrigin

theorem domain (A : Placement) (t : Term) (n : Nat) :
    (lookup A t n).isSome ↔ (n,.dupNeg) ∈ (compileRoot A t).nodes := by
  constructor
  · intro h
    apply (Compiler.CompiledForks.rootLookup_domain A t n).mp
    cases eq : rootLookup A t n <;> simp_all [lookup]
  · intro mem
    obtain ⟨d,hit,valid⟩ := Compiler.CompiledForks.compileRoot_fork A t n mem
    cases hr : d.right.uses with
    | nil => have h := valid.split.nonemptyRight; simp [hr] at h
    | cons => simp [lookup,fromOrigin,hit,hr]

theorem lookup_spec (found : lookup A t n = some q) :
    let g := compileRoot A t
    ∃ d, rootLookup A t n = some d ∧ Valid t ⟨g.nextId,g.nodes,g.wires⟩ n d ∧
      q.owner = d.owner ∧ q.left = absolute d d.left.uses ∧ q.right = absolute d d.right.uses ∧
      q.right.head? = some q.cut := by
  have mem := (domain A t n).mp (Option.isSome_iff_exists.mpr ⟨q,found⟩)
  obtain ⟨d,hit,valid⟩ := Compiler.CompiledForks.compileRoot_fork A t n mem
  cases hr : d.right.uses with
  | nil => have h := valid.split.nonemptyRight; simp [hr] at h
  | cons hd tl =>
    simp only [lookup,hit,Option.bind_some,fromOrigin,hr,List.head?_cons,Option.map_some,Option.some.injEq] at found
    subst q
    exact ⟨d,hit,valid,rfl,rfl,by simp [absolute,hr],rfl⟩

structure Truth (t : Term) (q : Request) : Prop where
  nonemptyLeft : 0 < q.left.length
  nonemptyRight : 0 < q.right.length
  separate : ∀ use ∈ q.left, use ∉ q.right
  cutHead : q.right.head? = some q.cut
  lexical : ∀ use ∈ q.left ++ q.right, Source.binderAt t use = some q.owner

theorem truth (found : lookup A t n = some q) : Truth t q := by
  obtain ⟨d,_,valid,owner,left,right,cut⟩ := lookup_spec found
  refine ⟨by simpa [left,absolute] using valid.split.nonemptyLeft,
    by simpa [right,absolute] using valid.split.nonemptyRight,?_,cut,?_⟩
  · intro use hl hr
    rw [left] at hl
    rw [right] at hr
    obtain ⟨l,inL,rfl⟩ := List.mem_map.mp hl
    obtain ⟨r,inR,eq⟩ := List.mem_map.mp hr
    have same : r.1 = l.1 := by simpa using eq
    exact valid.separate l.1 (List.mem_map_of_mem inL) (same ▸ List.mem_map_of_mem inR)
  · intro use h
    rw [left,right,absolute,absolute,← List.map_append] at h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    rw [owner]
    exact valid.absolute_binder (List.mem_map_of_mem hu)

/-- Both branch lists occur consecutively, in compiler order, in the
    complete list of uses of this binder. -/
theorem ordered_interval (found : lookup A t n = some q) :
    ∃ d, rootLookup A t n = some d ∧
      ∃ before after, absolute d d.sites = before ++ (q.left ++ q.right) ++ after := by
  obtain ⟨d,hit,valid,_,left,right,_⟩ := lookup_spec found
  obtain ⟨before,after,eq⟩ := valid.split.interval
  exact ⟨d,hit,absolute d before,absolute d after,by simp [left,right,eq,absolute]⟩

/-- Compare the independent source request with the stored initial record. -/
def toPhysical (q : Request) : GroupedRequestOrigins.Request :=
  ⟨.source q.owner,q.cut,⟨q.left,q.right⟩⟩

theorem physical_request (A : Placement) (t : Term) (n : Nat) :
    GroupedRequestMachine.rootRequest A t n = (lookup A t n).map toPhysical := by
  cases hit : rootLookup A t n with
  | none => simp [lookup,GroupedRequestMachine.rootRequest,hit]
  | some d => cases hr : d.right.uses with
    | nil => simp [lookup,fromOrigin,GroupedRequestMachine.rootRequest,hit,hr]
    | cons h tl => simp [lookup,fromOrigin,GroupedRequestMachine.rootRequest,hit,hr,
        toPhysical,absolute,GroupedRequestMachine.absoluteUses]

private theorem lookup_mem {nodes : List (Nat × α)} (ids : (nodes.map Prod.fst).Nodup)
    (live : (i,a) ∈ nodes) : nodes.lookup i = some a := by
  induction nodes with
  | nil => cases live
  | cons v vs ih =>
    obtain ⟨j,b⟩ := v
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ids
    rcases List.mem_cons.mp live with eq | mem
    · cases eq; simp
    · have hi : i ∈ vs.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) mem
      have ne : i ≠ j := fun eq => fresh (eq ▸ hi)
      simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using ih tail mem

theorem physical_key (closed : t.Closed) (found : lookup A t n = some q) :
    GroupedStackOrder.keyAt (GroupedRequestMachine.init A t) n = some (.source q.owner,q.cut) := by
  have request := physical_request A t n
  rw [found,Option.map_some] at request
  have live := (domain A t n).mp (Option.isSome_iff_exists.mpr ⟨q,found⟩)
  have mem : (n,Cell.core .dupNeg (GroupedRequestMachine.seed A t n .dupNeg)) ∈
      (GroupedRequestMachine.init A t).nodes :=
    List.mem_map_of_mem (f := fun (v : Nat × Tag) =>
      (v.1,(Cell.core v.2 (GroupedRequestMachine.seed A t v.1 v.2) : GroupedRequestMachine.Node))) live
  have ids := ReachableNodeIds.of_wellFormed (GroupedRequestMachine.implementation.initialWF A t closed)
  change ((GroupedRequestMachine.init A t).nodes.map Prod.fst).Nodup at ids
  have hit := lookup_mem ids mem
  simp [GroupedStackOrder.keyAt,hit,GroupedRequestMachine.seed,request,GroupedRequestOrigins.Label.request,toPhysical]

end S8S10.PortOrigin.SourceForkRequests
