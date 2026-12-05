import S8S10.NativeReturnLinearCompiler

namespace S8S10.PortOrigin.NativeReturnFanRoute

open Compiler
open NativeReturnLinearCompiler (rootCursor cursor_extends UniqueFunction)
open BinderUsePartition (Tree layout build_layout)

private def lamStart (s : Builder) (sink : Endpoint) := (s.cell .lam).link sink (.port s.next 0)
private def appStart (s : Builder) (sink : Endpoint) :=
  ((lamStart s sink).cell .app).link (.port s.next 2) (.port (s.next+1) 2)
private def argument (A : Placement) (owner : Source.Addr) (sink : Endpoint) (s : Builder) (arg : Term) :=
  emit A (owner ++ [.body,.arg]) (.port (s.next+1) 1) (appStart s sink) arg

private theorem emit_form (active : A (owner ++ [.body]) = true) :
    (emit A owner sink s (.lam (.app (.var 0) arg))).1 =
      bindTree (argument A owner sink s arg).1 (.port s.next 1)
        (.port (s.next+1) 0 :: binderSinks (argument A owner sink s arg).2) := by
  simp only [emit,active,if_true,List.cons_append,List.nil_append,binderSinks,List.filterMap_cons]
  simp only [argument,List.append_assoc]
  rfl

private theorem sinks_empty_iff : binderSinks (emit A path sink s arg).2 = [] ↔ lexicalSites 0 arg = [] := by
  rw [← binder_locations,← location_paths arg A path sink s 0]
  simp only [List.map_eq_nil_iff]

private theorem multi_root (s : Builder) (source x y : Endpoint) (xs : List Endpoint) :
    (s.next,Tag.dupNeg) ∈ (bindTree s source (x :: y :: xs)).nodes ∧
      (source,.port s.next 0) ∈ (bindTree s source (x :: y :: xs)).wires := by
  obtain ⟨l,r,shape⟩ : ∃ l r, layout s.next (x :: y :: xs) = Tree.fork s.next l r := ⟨_,_,rfl⟩
  obtain ⟨_,nodes,wires⟩ := build_layout (id : Endpoint → Endpoint) s source (x :: y :: xs)
  simp only [List.map_id,shape,Tree.nodes,Tree.wires] at nodes wires
  constructor
  · rw [nodes]; simp
  · rw [wires]; simp

private theorem app_live {start : Builder}
    (located : rootCursor A source owner = some (.lam (.app (.var 0) arg),localSink,start))
    (active : A (owner ++ [.body]) = true) :
    (start.next+1,Tag.app) ∈ (compileRoot A source).nodes := by
  have ext := cursor_extends located
  have argExt := CompiledForks.emit_extends A (owner ++ [.body,.arg]) (.port (start.next+1) 1) (appStart start localSink) arg
  have node : (start.next+1,Tag.app) ∈ (argument A owner localSink start arg).1.nodes :=
    argExt.nodes (by simp [appStart,lamStart,Builder.cell,Builder.link])
  have after := (CompiledForks.bind_extends (argument A owner localSink start arg).1 (.port start.next 1)
    (.port (start.next+1) 0 :: binderSinks (argument A owner localSink start arg).2)).nodes node
  rw [← emit_form active] at after
  exact List.mem_reverse.mpr (ext.nodes after)

/-- For any number of additional uses in arg, the active APP.function has
an actual binder-read path to the original lambda. A path is not a direct edge. -/
theorem compile_path {start : Builder}
    (located : rootCursor A source owner = some (.lam (.app (.var 0) arg),localSink,start))
    (active : A (owner ++ [.body]) = true) :
    BinderReadPath (compileRoot A source) (.port (start.next+1) 0) (.port start.next 1) := by
  have ext := cursor_extends located
  apply bindTree_read_path (argument A owner localSink start arg).1 (.port start.next 1)
    (.port (start.next+1) 0 :: binderSinks (argument A owner localSink start arg).2)
  · intro n mem
    rw [← emit_form active] at mem
    exact List.mem_reverse.mpr (ext.nodes mem)
  · intro w mem
    rw [← emit_form active] at mem
    exact .inl (List.mem_reverse.mpr (ext.wires mem))
  · exact List.mem_cons_self

/-- An extra source occurrence allocates a genuine negative binder fan at
the lambda root. The endpoint is not silently replaced by the APP principal. -/
theorem multiple_root_fan {start : Builder}
    (located : rootCursor A source owner = some (.lam (.app (.var 0) arg),localSink,start))
    (active : A (owner ++ [.body]) = true) (more : lexicalSites 0 arg ≠ []) :
    ∃ fan, (fan,Tag.dupNeg) ∈ (compileRoot A source).nodes ∧
      (compileRoot A source).HasWire (.port start.next 1) (.port fan 0) := by
  have extra : binderSinks (argument A owner localSink start arg).2 ≠ [] := by
    intro empty
    exact more (sinks_empty_iff.mp empty)
  cases eq : binderSinks (argument A owner localSink start arg).2 with
  | nil => exact False.elim (extra eq)
  | cons y ys =>
    obtain ⟨node,wire⟩ := multi_root (argument A owner localSink start arg).1 (.port start.next 1)
      (.port (start.next+1) 0) y ys
    rw [← eq,← emit_form active] at node wire
    have ext := cursor_extends located
    exact ⟨_,List.mem_reverse.mpr (ext.nodes node),.inl (List.mem_reverse.mpr (ext.wires wire))⟩

/-- In the actual closed compilation, a fan-root edge and a direct APP
edge cannot coexist: endpoint uniqueness and different node tags exclude it. -/
theorem multiple_not_direct {start : Builder} (closed : source.Closed)
    (located : rootCursor A source owner = some (.lam (.app (.var 0) arg),localSink,start))
    (active : A (owner ++ [.body]) = true) (more : lexicalSites 0 arg ≠ []) :
    ¬ (compileRoot A source).HasWire (.port start.next 1) (.port (start.next+1) 0) := by
  intro direct
  obtain ⟨fan,node,wire⟩ := multiple_root_fan located active more
  have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed A source closed)
  have same := unique_mate reg.unique wire direct
  have ids := (Endpoint.port.inj same).1
  rw [ids] at node
  have bad := reg.tag_eq node (app_live located active)
  contradiction

/-- With extra uses, the APP's first physical hop is a selected auxiliary
of a real binder fan, followed from its principal by the remaining route.
This exposes the branch needed by a future dynamic report argument. -/
theorem multiple_function_route {start : Builder} (closed : source.Closed)
    (located : rootCursor A source owner = some (.lam (.app (.var 0) arg),localSink,start))
    (active : A (owner ++ [.body]) = true) (more : lexicalSites 0 arg ≠ []) :
    ∃ fan slot,
      (compileRoot A source).HasWire (.port (start.next+1) 0) (.port fan slot) ∧
      (slot = 1 ∨ slot = 2) ∧ (fan,Tag.dupNeg) ∈ (compileRoot A source).nodes ∧
      BinderReadPath (compileRoot A source) (.port fan 0) (.port start.next 1) := by
  have path := compile_path located active
  cases path with
  | direct wire => exact False.elim (multiple_not_direct closed located active more wire.symm)
  | via wire aux fan rest => exact ⟨_,_,wire,aux,fan,rest⟩

/-- Exact converse for the immediate active-function class: the original
compiler edge is direct precisely when this is the singleton binder use. -/
theorem direct_iff_unique {start : Builder} (closed : source.Closed)
    (located : rootCursor A source owner = some (.lam (.app (.var 0) arg),localSink,start))
    (active : A (owner ++ [.body]) = true) :
    (compileRoot A source).HasWire (.port start.next 1) (.port (start.next+1) 0) ↔
      UniqueFunction (.app (.var 0) arg) := by
  constructor
  · intro wire
    have empty : lexicalSites 0 arg = [] := by
      by_cases empty : lexicalSites 0 arg = []
      · exact empty
      · exact False.elim (multiple_not_direct closed located active empty wire)
    simp [UniqueFunction,lexicalSites,empty]
  · intro unique
    exact NativeReturnLinearCompiler.compile_direct located unique active

/-- Window-facing converse for a certified immediate function occurrence.
The marked object's singleton condition is characterized, not inferred from
arbitrary request marks. -/
theorem window_direct_iff {start : Builder} (closed : source.Closed)
    (w : MultiOwnerBodyReturn.Window f s u)
    (located : rootCursor A source f.owner.origin = some (.lam f.body,localSink,start))
    (functionUse : f.body = .app (.var 0) arg) (active : A (f.owner.origin ++ [.body]) = true) :
    (compileRoot A source).HasWire (.port start.next 1) (.port (start.next+1) 0) ↔
      UniqueFunction w.objectBody.erase := by
  rw [functionUse] at located
  simpa only [w.shape,functionUse] using direct_iff_unique closed located active

end S8S10.PortOrigin.NativeReturnFanRoute
