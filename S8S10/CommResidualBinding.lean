import S8S10.CommResidualPorts
import S8S10.ForkChainLabels

namespace S8S10.PortOrigin.CommResidualBinding

open Source (Addr subtermAt binderAt)
open Compiler.CompiledForks (Origin rootLookup)
open CompilerForkPath (arm)
open GroupedRequestMachine (rootRequest absoluteUses)
open GroupedRequestOrigins (Request History)
open FirstForkBinding (Event object)
open Development (Mark)
open FiniteSourceHistory (initial step run)
open CommResidualPorts (cell Labels)
open RepeatedSource (markAt)

variable {id cid : Nat}

/-- The two coordinates are independent source positions, a usage of x
    in the function body and a usage of y in the argument lambda body. -/
def labels (d e : Origin) (v w : Addr) : Mark × Mark :=
  let copy := [d.owner ++ .body :: v]
  (⟨e.owner ++ .body :: w,copy⟩,⟨e.owner,copy⟩)

theorem ordered (outer : rootLookup A t id = some d) (left : rootRequest A t id = some q)
    (inner : rootLookup A t cid = some e) (right : rootRequest A t cid = some r) (i j : Bool) :
    cell q r i j = (arm d i).flatMap (fun v => (arm e j).map (labels d e v)) := by
  obtain ⟨_,f,qo,_,qa⟩ := GroupedRequestMachine.rootRequest_lexical left
  cases Option.some.inj (f.symm.trans outer)
  obtain ⟨_,f,ro,_,ra⟩ := GroupedRequestMachine.rootRequest_lexical right
  cases Option.some.inj (f.symm.trans inner)
  have single : q.owner.marks = [⟨d.owner,[]⟩] := by rw [qo]; rfl
  rw [cell,ro,GroupedRequestOrigins.through_marks_single q i single (show (q.copyBase (.source e.owner)).marks = [_] from rfl)]
  simp [CommResidualPorts.entries,(qa i).1,(ra j).1,ForkChainLabels.absolute_arm,List.map_map,
    Function.comp_def,List.flatMap_map,Lineage.inserted]
  rfl

abbrev ownerAt (cut inner v : Addr) := cut ++ (v ++ inner)
abbrev variableAt (cut inner v w : Addr) := ownerAt cut inner v ++ .body :: w

theorem wireAt_after (ev : Event A t id d q cut path actual payload s) (inside : rootLookup A t cid = some e)
    (atArg : e.owner = object cut path)
    (same : RepeatedLocalHistory.subtree pre cut = RepeatedLocalHistory.subtree (initial t) cut)
    (fire : step pre cut = some u) (hv : v ∈ arm d i) (hw : w ∈ arm e j) :
    markAt u (variableAt cut path v w) = some (labels d e v w).1 ∧
    markAt u (ownerAt cut path v) = some (labels d e v w).2 ∧
    binderAt u.erase (variableAt cut path v w) = some (ownerAt cut path v) := by
  let base := (cut ++ [.fn]) ++ [.body]
  let arg := cut ++ [.arg]
  let b := CompiledForkBeta.stamp base d.body
  let a := CompiledForkBeta.stamp arg actual
  have marked := (CompiledForkBeta.initial_subtree t cut).trans (congrArg _ ev.redex)
  change RepeatedLocalHistory.subtree (initial t) cut = some (.app ⟨cut,[]⟩ (.lam ⟨cut ++ [.fn],[]⟩ b) a) at marked
  have fnVar := CompiledForkCells.valid_arm (CompiledForkCells.valid_lookup ev.fork) i v hv
  have argVar := CompiledForkCells.valid_arm (CompiledForkCells.valid_lookup inside) j w hw
  have lam := SourceEventCells.inside_actual ev.redex (atArg ▸ (CompiledForkCells.valid_lookup inside).lambda)
  have leaf : subtermAt actual (path ++ .body :: w) = some (.var (w.count .body)) :=
    (LampingProjection.descend lam (.body :: w)).trans argVar
  have uses : subtermAt b.erase v = some (.var (v.count .body)) := by simpa [b,CompiledForkBeta.stamp_erase] using fnVar
  have owns : CopiedSourceBinder.Owns a.erase path w := by
    rw [show a.erase = actual from CompiledForkBeta.stamp_erase ..]
    exact ⟨_,lam,argVar⟩
  have markV := CompiledForkBeta.mark_stamp d.body base v fnVar
  obtain ⟨lex,x,y⟩ := CopiedSourceBinder.event fire (same.trans marked) owns uses uses markV markV
    (CompiledForkBeta.mark_stamp actual arg _ leaf) (CompiledForkBeta.mark_stamp actual arg _ lam)
  refine ⟨?_,?_,lex.mpr rfl⟩
  · simpa [variableAt,ownerAt,labels,atArg,ev.atFn,object,Lineage.inserted,arg,base,List.append_assoc] using x
  · simpa [ownerAt,labels,atArg,ev.atFn,object,Lineage.inserted,arg,base,List.append_assoc] using y

theorem wireAt (ev : Event A t id d q cut path actual payload s) (inside : rootLookup A t cid = some e)
    (atArg : e.owner = object cut path) (hv : v ∈ arm d i) (hw : w ∈ arm e j) :
    markAt s (variableAt cut path v w) = some (labels d e v w).1 ∧
    markAt s (ownerAt cut path v) = some (labels d e v w).2 ∧
    binderAt s.erase (variableAt cut path v w) = some (ownerAt cut path v) :=
  wireAt_after ev inside atArg rfl ev.fire hv hw

theorem bound (ev : Event A t id d q cut path actual payload s)
    (inside : rootLookup A t cid = some e) (req : rootRequest A t cid = some r) (atArg : e.owner = object cut path)
    (mem : (x,b) ∈ cell q r i j) : VariablePortReference.owner s x = some b := by
  rw [ordered ev.fork ev.req inside req] at mem
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp h
  have hx := congrArg Prod.fst eq
  have hb := congrArg Prod.snd eq
  obtain ⟨atX,atB,lex⟩ := wireAt ev inside atArg hv hw
  have ran : run (initial t) [cut] = some s := by simp [run,ev.fire]
  exact (VariablePortReference.owner_iff ran).mpr ⟨_,_,atX.trans (congrArg some hx),atB.trans (congrArg some hb),lex⟩

theorem total (ev : Event A t id d q cut path actual payload s)
    (inside : rootLookup A t cid = some e) (req : rootRequest A t cid = some r) (atArg : e.owner = object cut path)
    (pos : FrozenSocketOrigins.locate g p = some o) (moving : o.request = some q)
    (neg : FrozenSocketOrigins.locate g n = some (.object (.splitter r))) (i j : Bool) :
    CommResidualPorts.read g p n s i j = some (cell q r i j) := by
  rw [CommResidualPorts.read_of pos moving neg]
  apply congrArg some
  apply List.filter_eq_self.mpr
  rintro ⟨x,b⟩ mem
  exact beq_iff_eq.mpr (bound ev inside req atArg mem)

theorem choice (ev : Event A t id d q cut path actual payload s)
    (inside : rootLookup A t cid = some e) (req : rootRequest A t cid = some r) (atArg : e.owner = object cut path)
    (pos : FrozenSocketOrigins.locate g p = some o) (moving : o.request = some q)
    (neg : FrozenSocketOrigins.locate g n = some (.object (.splitter r))) :
    BindingChoice.select (CommResidualPorts.read g p n s) = some false := by
  have all := total ev inside req atArg pos moving neg
  apply BindingChoice.select_by_occupancy false (fun i j => by simp [all])
  intro i j
  obtain ⟨v,hv⟩ := CompiledForkCells.populated (CompiledForkCells.valid_lookup ev.fork) i
  obtain ⟨w,hw⟩ := CompiledForkCells.populated (CompiledForkCells.valid_lookup inside) j
  rw [Patch.supports_comm,BindingChoice.binding,all,ordered ev.fork ev.req inside req]
  simp only [Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem,iff_true]
  exact ⟨_,List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨w,hw,rfl⟩⟩⟩

end S8S10.PortOrigin.CommResidualBinding
