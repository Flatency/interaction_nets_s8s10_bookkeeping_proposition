import S8S10.NativeReturnSourceTether

namespace S8S10.PortOrigin.NativeReturnLinearCompiler

open Compiler
open Source (Addr subtermAt)

/-- Source-only linearity: precisely the body's function leaf belongs to
this binder; other leaves may belong to nested or external binders. -/
def UniqueFunction (body : Term) : Prop := lexicalSites 0 body = [[.fn]]

/-- The source condition forces the immediate function to be var 0 and
excludes every additional occurrence of this binder in the argument. -/
theorem unique_function_shape (linear : UniqueFunction body) :
    ∃ arg, body = .app (.var 0) arg ∧ lexicalSites 0 arg = [] := by
  let A : Placement := fun _ => true
  let s : Builder := ⟨0,[],[]⟩
  have member : [.fn] ∈ (useLocations A [] (.pin 0) s 0 body).map Prod.fst := by
    rw [location_paths,linear]
    simp
  obtain ⟨⟨path,sink⟩,found,eq⟩ := List.mem_map.mp member
  dsimp only at eq
  subst path
  have atFn := (location_iff body A [] (.pin 0) s 0 [.fn]).mp ⟨sink,found⟩
  cases body with
  | var => simp [subtermAt] at atFn
  | lam => simp [subtermAt] at atFn
  | app fn arg =>
    have same : fn = .var 0 := by simpa [subtermAt] using atFn
    subst fn
    refine ⟨arg,rfl,?_⟩
    change lexicalSites 0 (.app (.var 0) arg) = [[.fn]] at linear
    simpa [lexicalSites] using linear

/-- The marked Window identifies the body, but singleton binder use is
an explicit extra source hypothesis; it is not inferred from boundUses. -/
theorem window_unique (w : MultiOwnerBodyReturn.Window f s u)
    (linear : UniqueFunction w.objectBody.erase) : UniqueFunction f.body := by
  simpa only [w.shape] using linear

private theorem no_sinks (absent : lexicalSites 0 arg = []) :
    binderSinks (emit A path sink s arg).2 = [] := by
  have empty : useLocations A path sink s 0 arg = [] :=
    List.map_eq_nil_iff.mp ((location_paths arg A path sink s 0).trans absent)
  rw [← binder_locations,empty]
  rfl

/-- A unique binder-use at APP.function creates the literal direct edge in
the lambda's output builder, for arbitrary surrounding builder and placement. -/
theorem emit_direct (linear : UniqueFunction body) (active : A (path ++ [.body]) = true) :
    ((.port s.next 1,.port (s.next+1) 0) : Wire) ∈ (emit A path sink s (.lam body)).1.wires := by
  obtain ⟨arg,rfl,absent⟩ := unique_function_shape linear
  let start := (s.cell .lam).link sink (.port s.next 0)
  let appStart := (start.cell .app).link (.port s.next 2) (.port start.next 2)
  have none := no_sinks (A := A) (path := (path ++ [.body]) ++ [.arg])
    (sink := .port start.next 1) (s := appStart) absent
  change _ ∈ (bindTree (emit A (path ++ [.body]) (.port s.next 2) start (.app (.var 0) arg)).1
    (.port s.next 1) (binderSinks (emit A (path ++ [.body]) (.port s.next 2) start (.app (.var 0) arg)).2)).wires
  simp only [emit,active,if_true,List.cons_append,List.nil_append,binderSinks,List.filterMap_cons]
  change _ ∈ (bindTree _ (.port s.next 1) (.port start.next 0 :: binderSinks
    (emit A ((path ++ [.body]) ++ [.arg]) (.port start.next 1) appStart arg).2)).wires
  rw [none]
  exact List.mem_cons_self

/-- Follow the compiler's actual recursive calls. This returns a local
source term, its incoming socket and its pre-emission builder. -/
def cursor (A : Placement) (path : Addr) (sink : Endpoint) (s : Builder) (term : Term) :
    Addr → Option (Term × Endpoint × Builder)
  | [] => some (term,sink,s)
  | .body :: rest => match term with
    | .lam b => cursor A (path ++ [.body]) (.port s.next 2)
        ((s.cell .lam).link sink (.port s.next 0)) b rest
    | _ => none
  | .fn :: rest => match term with
    | .app f _ => cursor A (path ++ [.fn]) (.port s.next (if A path then 0 else 2))
        ((s.cell (if A path then .app else .lapp)).link sink (.port s.next (if A path then 2 else 0))) f rest
    | _ => none
  | .arg :: rest => match term with
    | .app f a =>
      let start := (s.cell (if A path then .app else .lapp)).link sink (.port s.next (if A path then 2 else 0))
      let fn := Endpoint.port s.next (if A path then 0 else 2)
      cursor A (path ++ [.arg]) (.port s.next 1) (emit A (path ++ [.fn]) fn start f).1 a rest
    | _ => none

private theorem extends_trans (a : CompiledForks.Extends s t) (b : CompiledForks.Extends t u) :
    CompiledForks.Extends s u := ⟨fun h => b.nodes (a.nodes h),fun h => b.wires (a.wires h)⟩

/-- The selected local output is included in the actual whole compilation;
no graph-containment or wire premise is supplied by the client. -/
theorem cursor_extends {start : Builder} (hit : cursor A path sink s term addr = some (part,localSink,start)) :
    CompiledForks.Extends (emit A (path ++ addr) localSink start part).1 (emit A path sink s term).1 := by
  induction addr generalizing path sink s term with
  | nil => cases hit; simp only [List.append_nil]; exact ⟨id,id⟩
  | cons b rest ih =>
    cases b <;> cases term <;> simp only [cursor] at hit <;> try contradiction
    · have sub := ih hit
      simp only [List.append_assoc,List.singleton_append] at sub
      exact extends_trans sub (CompiledForks.bind_extends ..)
    · have sub := ih hit
      simp only [List.append_assoc,List.singleton_append] at sub
      exact extends_trans sub (CompiledForks.emit_extends ..)
    · simpa only [List.append_assoc,List.singleton_append] using ih hit

abbrev initialBuilder : Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩
abbrev rootCursor (A : Placement) (source : Term) := cursor A [] (.port 0 0) initialBuilder source

/-- Exact compiler edge for the explicitly certified unique-use class at
any original source address. The cursor only follows syntax, not runtime wires. -/
theorem compile_direct {start : Builder}
    (located : rootCursor A source owner = some (.lam body,localSink,start))
    (linear : UniqueFunction body) (active : A (owner ++ [.body]) = true) :
    (compileRoot A source).HasWire (.port start.next 1) (.port (start.next+1) 0) := by
  have localWire := emit_direct (s := start) (sink := localSink) (path := owner) linear active
  have included := cursor_extends located
  have original := included.wires localWire
  exact .inl (List.mem_reverse.mpr original)

/-- Window-facing interface: exact source-use linearity and active APP
placement replace the previous direct-wire premise. The syntax cursor binds
the marked owner/body to this original compiler invocation. -/
theorem window_wire {start : Builder} (w : MultiOwnerBodyReturn.Window f s u)
    (located : rootCursor A source f.owner.origin = some (.lam f.body,localSink,start))
    (linear : UniqueFunction w.objectBody.erase) (active : A (f.owner.origin ++ [.body]) = true) :
    (compileRoot A source).HasWire (.port start.next 1) (.port (start.next+1) 0) :=
  compile_direct located (window_unique w linear) active

/-- The cursor agrees with the compiler's source-name index, including
all ancestor builders and placement choices. -/
theorem cursor_index {start : Builder}
    (hit : cursor A path sink s term addr = some (part,localSink,start)) :
    (CompiledSiteNames.termIndex A path sink s term).read (addr ++ q,role) =
      (CompiledSiteNames.termIndex A (path ++ addr) localSink start part).read (q,role) := by
  induction addr generalizing path sink s term with
  | nil => cases hit; simp
  | cons b rest ih =>
    cases b <;> cases term <;> simp only [cursor] at hit <;> try contradiction
    all_goals simpa only [CompiledSiteNames.termIndex,CompiledSiteNames.lamIndex,
      CompiledSiteNames.appIndex,List.cons_append,List.append_assoc,List.singleton_append] using ih hit

/-- The selected original source names resolve to these exact two compiler
handles. No inference from equality of projected marks is involved. -/
theorem compile_names {start : Builder}
    (located : rootCursor A source owner = some (.lam body,localSink,start))
    (linear : UniqueFunction body) (active : A (owner ++ [.body]) = true) :
    CompiledSiteNames.resolve A source (.site owner .syntax) = some (start.next,.lam) ∧
    CompiledSiteNames.resolve A source (.site (owner ++ [.body]) .syntax) = some (start.next+1,.app) := by
  obtain ⟨arg,rfl,_⟩ := unique_function_shape linear
  have lam := cursor_index (q := []) (role := .syntax) located
  have app := cursor_index (q := [.body]) (role := .syntax) located
  constructor
  · simpa only [List.append_nil,List.nil_append,rootCursor,CompiledSiteNames.resolve,CompiledSiteNames.index,
      CompiledSiteNames.termIndex,CompiledSiteNames.lamIndex] using lam
  · simpa only [List.nil_append,rootCursor,CompiledSiteNames.resolve,CompiledSiteNames.index,
      CompiledSiteNames.termIndex,CompiledSiteNames.lamIndex,CompiledSiteNames.appIndex,
      active,if_true,Builder.cell,Builder.link] using app

private theorem emit_nodes (active : A (path ++ [.body]) = true) :
    (s.next,Tag.lam) ∈ (emit A path sink s (.lam (.app (.var 0) arg))).1.nodes ∧
    (s.next+1,Tag.app) ∈ (emit A path sink s (.lam (.app (.var 0) arg))).1.nodes := by
  let start := (s.cell .lam).link sink (.port s.next 0)
  let appStart := (start.cell .app).link (.port s.next 2) (.port start.next 2)
  let out := emit A ((path ++ [.body]) ++ [.arg]) (.port start.next 1) appStart arg
  have ext := CompiledForks.emit_extends A ((path ++ [.body]) ++ [.arg]) (.port start.next 1) appStart arg
  have bind := CompiledForks.bind_extends out.1 (.port s.next 1)
    (binderSinks ((0,.port start.next 0) :: out.2))
  have left := bind.nodes (ext.nodes (show (s.next,Tag.lam) ∈ appStart.nodes by simp [appStart,start,Builder.cell,Builder.link]))
  have right := bind.nodes (ext.nodes (show (s.next+1,Tag.app) ∈ appStart.nodes by simp [appStart,start,Builder.cell,Builder.link]))
  simpa only [emit,active,if_true,List.cons_append,List.nil_append] using And.intro left right

private theorem initial_record {id : Nat} (closed : source.Closed)
    (live : (id,tag) ∈ (compileRoot A source).nodes) :
    ∃ name, CompiledSiteNames.seed (SourcePlacementRecovery.placement (refInit A source)) source id tag = some name ∧
      NativeRetainedFanNames.record (refInit A source) id tag = some (.input name) := by
  have noStep : Schedule.Steps (RefStep (fun _ _ _ => false)) 0 (refInit A source) (refInit A source) := .nil
  obtain ⟨tree,hit⟩ := (CompleteMeetingKeys.resident closed noStep).mp live
  have seedHit : TotalProducerHistory.extract
      (CompiledSiteNames.seed (SourcePlacementRecovery.placement (refInit A source)) source)
      (compileRoot A source) [] id tag = some tree := by
    simpa only [CompleteMeetingKeys.vertex,refInit,RefState.initialNet,List.foldl_nil] using hit
  obtain ⟨name,rfl,_,seed⟩ := TotalProducerHistory.base_input seedHit
  exact ⟨name,seed,by simpa only [NativeRetainedFanNames.record,
    RefState.source_of_steps closed noStep,Option.bind_some] using hit⟩

/-- Complete original producers at both derived endpoints are initial
input records, identified by the actual recovered compiler seed. -/
theorem compile_producers {start : Builder} (closed : source.Closed)
    (located : rootCursor A source owner = some (.lam body,localSink,start))
    (linear : UniqueFunction body) (active : A (owner ++ [.body]) = true) :
    ∃ lamName appName,
      CompiledSiteNames.seed (SourcePlacementRecovery.placement (refInit A source)) source start.next .lam = some lamName ∧
      NativeRetainedFanNames.record (refInit A source) start.next .lam = some (.input lamName) ∧
      CompiledSiteNames.seed (SourcePlacementRecovery.placement (refInit A source)) source (start.next+1) .app = some appName ∧
      NativeRetainedFanNames.record (refInit A source) (start.next+1) .app = some (.input appName) := by
  obtain ⟨arg,shape,_⟩ := unique_function_shape linear
  have nodes := emit_nodes (s := start) (sink := localSink) (arg := arg) active
  rw [← shape] at nodes
  have ext := cursor_extends located
  have lamLive : (start.next,Tag.lam) ∈ (compileRoot A source).nodes := List.mem_reverse.mpr (ext.nodes nodes.1)
  have appLive : (start.next+1,Tag.app) ∈ (compileRoot A source).nodes := List.mem_reverse.mpr (ext.nodes nodes.2)
  obtain ⟨lam,ls,lr⟩ := initial_record closed lamLive
  obtain ⟨app,as',ar⟩ := initial_record closed appLive
  exact ⟨lam,app,ls,lr,as',ar⟩

end S8S10.PortOrigin.NativeReturnLinearCompiler
