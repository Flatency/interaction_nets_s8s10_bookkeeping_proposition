import S8S10.CompilerSyntaxRead
import S8S10.CompiledForks
import S8S10.ReadbackBound
import S8S10.ReadbackSockets
import S8S10.ReferenceSource
import S8S10.Problem

namespace S8S10

open ReadbackSockets (ReadsAt)

private theorem first_index {id : Nat} {env : List Nat} (distinct : env.Nodup)
    (found : env[i]? = some id) : ∃ k : Fin env.length, k.val = i ∧ env.finIdxOf? id = some k := by
  obtain ⟨bound,value⟩ := List.getElem?_eq_some_iff.mp found
  refine ⟨⟨i,bound⟩,rfl,List.finIdxOf?_eq_some_iff.mpr ⟨value,?_⟩⟩
  intro j earlier same
  have eq : j.val = i := List.getElem?_inj j.isLt distinct (by
    rw [List.getElem?_eq_getElem j.isLt,found]
    exact congrArg some same)
  exact (Nat.ne_of_lt earlier) eq

private theorem Compiler.BinderReadPath.read_var {id : Nat} {env : List Nat} {k : Fin env.length}
    (path : Compiler.BinderReadPath g sink source)
    (endAt : source = .port id 1) (reg : FanNativeWires.Regular g) (label : (id,.lam) ∈ g.nodes)
    (idx : env.finIdxOf? id = some k) : ReadsAt g env sink (.var k.val) := by
  induction path with
  | direct wire => exact ReadbackSockets.var reg (endAt ▸ wire) label idx
  | via wire slot fan _ ih => exact ReadbackSockets.fan reg wire fan slot (ih endAt)

/-- Structural certificates for open fragments are interpreted by the
    executable observer in their lexical environment. -/
theorem Compiler.SyntaxAt.read (syntaxAt : Compiler.SyntaxAt g env sink t) (reg : FanNativeWires.Regular g) :
    ReadsAt g env sink t := by
  induction syntaxAt with
  | var distinct found lam path =>
    obtain ⟨_,rfl,index⟩ := first_index distinct found
    exact path.read_var rfl reg lam index
  | lam node link _ ih => exact ReadbackSockets.lam reg link node ih
  | app node link _ _ hf ha => exact ReadbackSockets.app reg link node hf ha
  | lapp node link _ _ hf ha => exact ReadbackSockets.lapp reg link node hf ha

/-- The distinguished demand is found through the external pin, so reading
    the input from an initial graph is insensitive to physical node names. -/
def Readback.graphInput? : Graph Tag → Option Term :=
  Quot.lift (fun g => Readback.readInput g (Readback.fuelBound g))
    (fun _ _ p => by dsimp only; rw [Readback.readInput_presentation p,Readback.fuelBound_presentation p])

/-- A left inverse to compilation for every closed input and every placement. -/
theorem Readback.graphInput_compile (A : Placement) (closed : t.Closed) :
    graphInput? (graphOf (compileRoot A t)) = some t := by
  let seed : Compiler.Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩
  let g := compileRoot A t
  have ext := Compiler.CompiledForks.emit_extends A [] (.port 0 0) seed t
  have demand : (0,.nfrcNeg) ∈ g.nodes := List.mem_reverse.mpr (ext.nodes (by simp [seed]))
  have root : g.HasWire (.pin 0) (.port 0 1) := .inl (List.mem_reverse.mpr (ext.wires (by simp [seed])))
  have reg : FanNativeWires.Regular g := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed A t closed)
  obtain ⟨_,body⟩ := (Compiler.compileRoot_syntax A t closed).read reg
  change readInput g (fuelBound g) = some t
  simpa [readInput,ReadbackSockets.mate_of_wire reg root,ReadbackSockets.label_of_mem reg demand,guard]
    using readAt_bound body

theorem compileRoot_injective_source {A B : Placement} (ht : t.Closed) (hu : u.Closed)
    (same : graphOf (compileRoot A t) = graphOf (compileRoot B u)) : t = u :=
  Option.some.inj ((Readback.graphInput_compile A ht).symm.trans
    ((congrArg Readback.graphInput? same).trans (Readback.graphInput_compile B hu)))

def RefState.source? (r : RefState) : Option Term := Readback.graphInput? (graphOf r.initialNet)

/-- Recover the unique source for a finite reference prefix, even when the
    current graph has consumed its root demand or all its syntax nodes. -/
theorem RefState.source_of_steps {A : Placement} (closed : t.Closed)
    (prefixRun : Schedule.Steps (RefStep o) k (refInit A t) r) : r.source? = some t := by
  unfold source?
  rw [RefState.initialNet_of_steps prefixRun]
  exact Readback.graphInput_compile A closed

end S8S10
