import S8S10.LampingProjection
import S8S10.SocketCausality
import S8S10.BindingChoice

namespace S8S10.PortOrigin.LampingSocketAccess

open Lamping
open Source (Addr)
open Development (Marked)
open PropagatedSocket (Socket Wire socket wires table)
open LampingProjection (AccessBinds encode accessBinds_iff)

/-- For a request from an initial substitution, recover the redex from
    the binder of its first use, check all other uses, and locate every
    object focus in the argument. This query reads no pairing decision. -/
def sourceCut (src : Term) (port : Socket) : Option Addr := do
  let use ← port.uses.head?
  let owner ← Source.binderAt src use
  let cut := owner.dropLast
  guard (owner == cut ++ [.fn])
  let some (.app (.lam _) _) := Source.subtermAt src cut | none
  guard (port.uses.all fun v => Source.binderAt src v == some owner)
  guard (!port.focus.isEmpty && port.focus.all ((cut ++ [Branch.arg]).isPrefixOf ·))
  return cut

def cutAt (r : RefState) (id : Nat) (tag : Tag) (b : Bool) : Option Addr := do
  let src ← r.source?
  let pin ← socket r id tag b
  sourceCut src pin

private theorem checked {b : Bool} (hit : (guard (b = true) : Option Unit) = some z) : b = true := by
  cases b <;> simp_all [guard]

theorem cut_lexical (hit : sourceCut src port = some cut) :
    (∃ body arg, Source.subtermAt src cut = some (.app (.lam body) arg)) ∧
    port.uses ≠ [] ∧ (∀ v ∈ port.uses, Source.binderAt src v = some (cut ++ [.fn])) ∧
    port.focus ≠ [] ∧ ∀ obj ∈ port.focus, (cut ++ [Branch.arg]).isPrefixOf obj = true := by
  unfold sourceCut at hit
  obtain ⟨v,head,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨owner,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,same,h⟩ := Option.bind_eq_some_iff.mp h
  have eq := beq_iff_eq.mp (checked same)
  split at h <;> try contradiction
  rename_i body arg found
  obtain ⟨_,uses,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,objs,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have allUses := checked uses
  obtain ⟨nonempty,inArg⟩ := Bool.and_eq_true_iff.mp (checked objs)
  exact ⟨⟨body,arg,found⟩,fun empty => by simp [empty] at head,
    fun w mem => (beq_iff_eq.mp (List.all_eq_true.mp allUses w mem)).trans (congrArg some eq),
    fun empty => by simp [empty] at nonempty,List.all_eq_true.mp inArg⟩

/-- A single use already forces the cut address when its function binds
    that use. The complete decoder additionally checks every object focus. -/
theorem cut_unique (hit : sourceCut src port = some cut)
    (otherUses : ∀ v ∈ port.uses, Source.binderAt src v = some (other ++ [.fn])) : cut = other := by
  obtain ⟨_,nonempty,uses,_⟩ := cut_lexical hit
  obtain ⟨v,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  exact List.append_cancel_right (Option.some.inj ((uses v mem).symm.trans (otherUses v mem)))

/-- One socket selects descendants of a copied object. Both parent
    addresses are read from the marked history, before querying any binder. -/
def Selects (port : Socket) (before next : Marked) (v : Addr) : Prop :=
  v ∈ FiniteSourceHistory.addresses next ∧
    ∃ root ∈ FiniteSourceHistory.addresses next, root.isPrefixOf v = true ∧
      ∃ use ∈ port.uses, ∃ obj ∈ port.focus,
        SourceEventOrigins.read before next root = some [use,obj]

variable {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B]
  [Lamping.Graph.FiniteNames W] (g : Lamping.Graph.Net AG.signature N B W) (root : B)

/-- A wire crosses a cell when both physical auxiliaries select the
    occurrence and the upstream root access observes its proposed binder. -/
def Cell (r : RefState) (p n : Nat) (before next : Marked) (i j : Bool) (v b : Addr) : Prop :=
  ∃ pos neg, socket r p .dupPos i = some pos ∧ socket r n .dupNeg j = some neg ∧
    Selects pos before next v ∧ Selects neg before next v ∧ AccessBinds g root v b

/-- Equality of wire support in both directions, including empty cells.
    A failed socket lookup cannot produce a witness. -/
theorem cell_iff (matching : AG.Matches g root (encode next.erase)) :
    Cell g root r p n before next i j v b ↔
    ∃ ws, table r before next p n i j = some ws ∧ (v,b) ∈ ws := by
  have side {s : Socket} : (v,b) ∈ wires before next s ↔
      Source.binderAt next.erase v = some b ∧ Selects s before next v :=
    PropagatedSocket.mem_wires
  cases hp : socket r p .dupPos i <;> cases hn : socket r n .dupNeg j <;>
    simp [Cell,table,hp,hn,List.mem_filter,side,accessBinds_iff g root matching]
  grind

/-- A missing physical socket leaves the query unresolved. An empty
    intersection between two successfully read sockets is an observed cell. -/
def Ready (r : RefState) (p n : Nat) : Prop :=
  ∀ i, (socket r p .dupPos i).isSome = true ∧ (socket r n .dupNeg i).isSome = true

theorem ready_iff : Ready r p n ↔ ∀ i j, (table r before next p n i j).isSome = true := by
  have one (i j : Bool) : (table r before next p n i j).isSome = true ↔
      (socket r p .dupPos i).isSome = true ∧ (socket r n .dupNeg j).isSome = true := by
    cases hp : socket r p .dupPos i <;> cases hn : socket r n .dupNeg j <;> simp [table,hp,hn]
  exact ⟨fun h i j => (one i j).mpr ⟨(h i).1,(h j).2⟩,fun h i => (one i i).mp (h i i)⟩

/-- Relate the executable source selector to graph observations. Readiness
    and uniqueness are required only for a successful selection. -/
theorem select_iff (matching : AG.Matches g root (encode next.erase)) :
    BindingChoice.select (table r before next p n) = some choice ↔
      Ready r p n ∧ ∀ d, PreservesBinding
        (fun i j => ∃ v b, Cell g root r p n before next i j v b) d ↔ d = choice := by
  have occupied (i j : Bool) : BindingChoice.binding (table r before next p n) i j ↔
      ∃ v b, Cell g root r p n before next i j v b := by
    simp only [cell_iff g root matching]
    cases read : table r before next p n i j with
    | none => simp [BindingChoice.binding,read]
    | some ws =>
      cases ws with
      | nil => simp [BindingChoice.binding,read]
      | cons w rest =>
        obtain ⟨v,b⟩ := w
        simp only [BindingChoice.binding,read,Option.any_some,List.isEmpty_cons,Bool.not_false,
          true_iff]
        exact ⟨v,b,_,rfl,List.mem_cons_self⟩
  rw [BindingChoice.select_eq_some_iff,ready_iff (before := before) (next := next)]
  simp only [PreservesBinding,occupied]

end S8S10.PortOrigin.LampingSocketAccess
