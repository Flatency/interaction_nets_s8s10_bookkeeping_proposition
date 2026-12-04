import S8S10.GroupedRequestOrigins
import S8S10.LocalRequestImplementation
import S8S10.BinderCutKeys

namespace S8S10.PortOrigin.GroupedRequestMachine

open GroupedRequestOrigins (History Request Label decision localNewborn)
open Compiler.CompiledForks (Origin rootLookup)

abbrev Record := Option Label
abbrev Node := Cell Record Empty

instance : DecidableEq Node
  | .core a p, .core b n =>
    if h : a = b ∧ p = n then isTrue (by rcases h with ⟨rfl,rfl⟩; rfl)
    else isFalse (by intro e; cases e; exact h ⟨rfl,rfl⟩)
  | .manager _ m, _ => nomatch m
  | _, .manager _ m => nomatch m

def absoluteUses (d : Origin) (side : Bool) : List Source.Addr :=
  (if side then d.right else d.left).uses.map fun u => d.owner ++ .body :: u.1

/-- The cut is the first variable occurrence on the right of this split. -/
def rootRequest (A : Placement) (t : Term) (id : Nat) : Option Request := do
  let d ← rootLookup A t id
  let first ← d.right.uses.head?
  return ⟨.source d.owner,d.owner ++ .body :: first.1,⟨absoluteUses d false,absoluteUses d true⟩⟩

theorem rootRequest_domain (A : Placement) (t : Term) (id : Nat) :
    (rootRequest A t id).isSome ↔ (id,.dupNeg) ∈ (compileRoot A t).nodes := by
  rw [← Compiler.CompiledForks.cutLabel_domain]
  unfold rootRequest Compiler.CompiledForks.cutLabel
  cases rootLookup A t id with
  | none => rfl
  | some d => cases hr : d.right.uses <;> simp [hr]

/-- Every stored position is bound by the recovered owner in the original
    source. This applies to both children of interior forks. -/
theorem rootRequest_lexical {id : Nat} (found : rootRequest A t id = some q) :
    ∃ d, rootLookup A t id = some d ∧ q.owner = .source d.owner ∧
      (Compiler.CompiledForks.cutLabel A t id = some (d.owner,q.cut)) ∧
      ∀ side, q.uses.get side = absoluteUses d side ∧
        ∀ p ∈ q.uses.get side, Source.binderAt t p = some d.owner := by
  have live := (rootRequest_domain A t id).mp (Option.isSome_iff_exists.mpr ⟨q,found⟩)
  obtain ⟨d,hit,valid⟩ := Compiler.CompiledForks.compileRoot_fork A t id live
  cases hr : d.right.uses with
  | nil => have h := valid.split.nonemptyRight; simp [hr] at h
  | cons head tail =>
    simp [rootRequest,hit,hr] at found
    cases found
    refine ⟨d,hit,rfl,by simp [Compiler.CompiledForks.cutLabel,hit,hr],?_⟩
    intro side
    constructor
    · cases side <;> rfl
    · intro p hp
      have mem : p ∈ absoluteUses d side := by cases side <;> exact hp
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
      apply valid.absolute_binder
      rw [List.map_append]
      cases side
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨u,hu,rfl⟩)

def decorate (g : Net Tag) (record : Nat → Tag → Record) : Net Node :=
  ⟨g.nodes.map (fun (n,a) => (n,.core a (record n a))),g.wires⟩

def eraseTag : Node → Tag
  | .core a _ => a
  | .manager _ m => nomatch m

def erase (g : Net Node) : Net Tag := g.mapLabels eraseTag

@[simp] theorem erase_decorate (g : Net Tag) (labels : Nat → Tag → Record) :
    erase (decorate g labels) = g := by
  cases g
  simp [erase,Net.mapLabels,decorate,eraseTag,List.map_map,Function.comp_def]

private theorem lookup_node {nodes : List (Nat × Node)} (unique : (nodes.map Prod.fst).Nodup)
    (live : (i,a) ∈ nodes) : nodes.lookup i = some a := by
  induction nodes with
  | nil => cases live
  | cons head tail ih =>
    obtain ⟨n,v⟩ := head
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp live with eq | mem
    · cases eq; simp
    · have hi : i ∈ tail.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) mem
      have ne : i ≠ n := fun eq => fresh (eq ▸ hi)
      simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using ih rest mem

/-- Recover the edge decoration of a reached net from its actual records. -/
theorem core_erase {g : Net Node} (hu : (g.nodes.map Prod.fst).Nodup) : EdgeDecoration (erase g) g := by
  let read : Nat → Tag → Record := fun n _ => do
    let .core _ p ← g.nodes.lookup n | none
    p
  have eq : decorate (erase g) read = g := by
    cases g with
    | mk ns ws =>
      unfold erase decorate Net.mapLabels
      simp only [Net.mk.injEq,List.map_map,and_true]
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      rintro ⟨n,a⟩ mem
      cases a with
      | manager _ m => exact nomatch m
      | core a p =>
        exact Prod.ext rfl (by simp [eraseTag,read,lookup_node hu mem])
  have core : EdgeDecoration (erase g) (decorate (erase g) read) := .core read
  rwa [eq] at core

theorem decorate_wellFormed (base : Net Tag) (labels : Nat → Tag → Record) (boundary : List Polarity) :
    (decorate base labels).wellFormedB (cellSignature Record Empty) boundary =
      base.wellFormedB nativeSignature boundary := by
  have ports : (decorate base labels).portList (cellSignature Record Empty) boundary =
      base.portList nativeSignature boundary := by
    simp [Net.portList,decorate,List.flatMap_map,cellSignature,nativeSignature]
  simp only [Net.wellFormedB,Net.polarized,ports]
  simp [decorate,List.map_map,Function.comp_def]

def rule : Node → Node → Option (S8S10.Patch Record Empty)
  | .core a p, .core b n => do
    let bit ← decision a b p n
    let rhs ← nativeRhs bit a b
    return ⟨decorate rhs (fun slot _ => localNewborn a b p n rhs slot),some (actionOf a b bit)⟩
  | .manager _ m, _ => nomatch m
  | _, .manager _ m => nomatch m

def machine : Machine Record Empty where
  rule := rule
  typed := by
    rintro (⟨a,p⟩ | ⟨_,m⟩) (⟨b,n⟩ | ⟨_,m⟩) k selected <;> try exact nomatch m
    simp only [rule] at selected
    obtain ⟨bit,_,next⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨rhs,valid,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    change (decorate rhs _).wellFormedB _ (rhsBoundary nativeSignature a b) = true
    rw [decorate_wellFormed]
    exact nativeRhs_valid a b bit rhs valid

/-- Initial syntax labels refer to the original syntax. The fan population
    comes directly from the compiler's complete use partitions. -/
def seed (A : Placement) (t : Term) : Nat → Tag → Record :=
  let original := Lineage.inputLabels (LocalRequestImplementation.input A t)
  fun id a =>
    if a = .dupNeg then (rootRequest A t id).map .fork
    else do
      let .syntax m ← original.lookup id | none
      return .syntax (.source m.origin)

def init (A : Placement) (t : Term) := decorate (compileRoot A t) (seed A t)

def implementation : Implementation Record Empty where
  toMachine := machine
  initial := init
  decoration A t _ := .core (seed A t)
  initialWF A t closed := by
    change (decorate (compileRoot A t) _).wellFormedB _ _ = true
    rw [decorate_wellFormed]
    exact compileRoot_wellFormed A t closed

theorem no_managers : NoExtraManagers implementation := emptyManager_class implementation

end S8S10.PortOrigin.GroupedRequestMachine
