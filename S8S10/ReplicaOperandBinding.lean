import S8S10.ReplicaBinding

namespace S8S10.PortOrigin.ReplicaOperandBinding

open Source (Addr subtermAt)
open Development (Marked)
open FiniteSourceHistory (initial step)
open Compiler.CompiledForks (Origin rootLookup)
open CompilerForkPath (arm positions)
open ReplicaBinding (Wire wire)

/-- Resolve the original variable twice: once from the COMM column and
    once from the operand of the copied application. The negative use
    group supplies variable copies; the positive group, within the
    ancestor's selected scope, supplies candidate lambda copies. -/
def probe (u : Marked) (cut owner : Addr) (rows cols : Bool → List Addr)
    (mask selected : List Addr) (operand : Addr) (i j : Bool) : Option (List ReplicaBinding.Wire) := do
  let [inside] := selected | none
  guard ((((cut ++ [.arg]) ++ owner) ++ .body :: inside) == operand)
  let binders := fun b => (rows b).filter mask.contains
  let copies ← SourceEventCells.probe u cut owner inside cols binders j i
  return copies.map (fun v => wire cut owner v inside)

def expected (cut owner inside : Addr) (uses : List Addr) : List ReplicaBinding.Wire :=
  uses.map (fun v => wire cut owner v inside)

private theorem mask_arm (d : Origin) (b : Bool) :
    (arm d b).filter (positions d).contains = arm d b := by
  apply List.filter_eq_self.mpr
  intro x hx
  apply List.contains_iff_mem.mpr
  cases b
  · exact List.mem_append_left _ hx
  · exact List.mem_append_right _ hx

private theorem shared_arm {id : Nat} (v : Compiler.CompiledForks.Valid t g id c) (i j : Bool) :
    (arm c j).filter (arm c i).contains = if i = j then arm c i else [] := by
  have self (xs : List Addr) : xs.filter xs.contains = xs := List.filter_eq_self.mpr (by simp)
  have apart : ∀ x ∈ arm c false, x ∉ arm c true := v.separate
  cases i <;> cases j <;> simp only [↓reduceIte,reduceCtorEq,self]
  · exact List.filter_eq_nil_iff.mpr (fun x hx h => apart x (List.contains_iff_mem.mp h) hx)
  · exact List.filter_eq_nil_iff.mpr (fun x hx h => apart x hx (List.contains_iff_mem.mp h))

/-- Both new producers refer to one beta, which may be nested in an
    arbitrary source. The two occurrences of the child group in the
    certificate stand for groups recovered from the two producers. -/
theorem compiled {childId innerId : Nat}
    (child : rootLookup A src childId = some c) (inner : rootLookup A src innerId = some e)
    (atFn : c.owner = cut ++ [.fn]) (atArg : e.owner = (cut ++ [.arg]) ++ owner)
    (redex : subtermAt src cut = some (.app (.lam c.body) actual))
    (selectedParent : arm parent branch = positions c)
    (atColumn : arm e column = [inside])
    (atOperand : operand = ((cut ++ [.arg]) ++ owner) ++ .body :: inside) :
    ∃ u, step (initial src) cut = some u ∧
      (∀ i j, probe u cut owner (arm c) (arm c) (arm parent branch) (arm e column) operand i j =
        some (if i = j then expected cut owner inside (arm c i) else [])) ∧
      BindingChoice.select (probe u cut owner (arm c) (arm c) (arm parent branch) (arm e column) operand) =
        some true := by
  have ev := CompiledForkCells.valid_lookup inner
  have owned : CopiedSourceBinder.Owns actual owner inside :=
    ⟨e.body,SourceEventCells.inside_actual redex (atArg ▸ ev.lambda),
      CompiledForkCells.valid_arm ev column inside (atColumn ▸ List.mem_singleton_self _)⟩
  obtain ⟨u,fire,inter,_⟩ := CompiledForkCells.lexical_split child atFn redex owned
  have cv := CompiledForkCells.valid_lookup child
  have cells (i j : Bool) : probe u cut owner (arm c) (arm c) (arm parent branch) (arm e column) operand i j =
      some (if i = j then expected cut owner inside (arm c i) else []) := by
    simp only [probe,atColumn,atOperand,beq_self_eq_true,selectedParent,mask_arm]
    rw [inter,shared_arm cv i j]
    by_cases eq : i = j <;> simp [eq,expected,guard]
  refine ⟨u,fire,cells,BindingChoice.select_by_occupancy true (fun i j => by simp [cells]) ?_⟩
  intro i j
  by_cases eq : i = j
  · obtain rfl := eq
    obtain ⟨x,hx⟩ := CompiledForkCells.populated cv i
    simp only [BindingChoice.binding,cells,if_true,Option.any_some,Bool.not_eq_true',
      List.isEmpty_eq_false_iff_exists_mem,Patch.supports_ann,beq_self_eq_true,iff_true]
    exact ⟨_,List.mem_map_of_mem (f := fun v => wire cut owner v inside) hx⟩
  · simp [BindingChoice.binding,cells,eq,Patch.supports_ann]

end S8S10.PortOrigin.ReplicaOperandBinding
