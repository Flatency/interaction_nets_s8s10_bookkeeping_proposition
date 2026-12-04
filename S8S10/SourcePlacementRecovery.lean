import S8S10.CompiledInput
import S8S10.BinderCutKeys

namespace S8S10.PortOrigin.SourcePlacementRecovery

open Compiler (Builder emit ContainsBuilder useLocations)
open Compiler.CompiledForks (rootLookup Origin lookup Extends)
open Readback (mate label view View)
open ReadbackSockets (mate_of_wire label_of_mem)
open FanNativeWires (Regular)

private def entry (g : Net Tag) : Option Endpoint := do
  let some (.port n 1) := mate g (.pin 0) | none
  guard (label g n == some .nfrcNeg)
  return .port n 0

private def child (g : Net Tag) (e : Endpoint) (edge : Branch) : Option Endpoint :=
  match view g e, edge with
  | .abstraction n, .body => some (.port n 2)
  | .application f _, .fn => some f
  | .application _ a, .arg => some a
  | _,_ => none

def focus (g : Net Tag) (path : List Branch) : Option Endpoint :=
  path.foldl (fun e b => e.bind (fun sink => child g sink b)) (entry g)

/-- Only application occurrences have placement bits. Other addresses get
    the conservative default, including paths which do not exist. -/
def fromGraph (g : Net Tag) : Placement := fun path =>
  (focus g path).any fun e =>
    match view g e with
    | .application (.port _ 0) _ => true
    | _ => false

def placement (r : RefState) := fromGraph r.initialNet

def Agrees (A B : Placement) (path : List Branch) : Term → Prop
  | .var _ => True
  | .lam b => Agrees A B (path ++ [.body]) b
  | .app f x => A path = B path ∧ Agrees A B (path ++ [.fn]) f ∧ Agrees A B (path ++ [.arg]) x

private theorem prior {start out : Builder} (inside : ContainsBuilder g out) (sub : Extends start out) : ContainsBuilder g start :=
  ⟨fun _ h => inside.nodes _ (sub.nodes h),fun _ h => inside.wires _ (sub.wires h)⟩

private theorem snoc (here : focus g path = some e) :
    focus g (path ++ [b]) = child g e b := by
  simp only [focus,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact congrArg (fun cur => cur.bind fun sink => child g sink b) here

private theorem compiled_agrees (t : Term) (A : Placement) (g : Net Tag) (reg : Regular g)
    (path sink) (s : Builder) (here : focus g path = some sink) (inside : ContainsBuilder g (emit A path sink s t).1) :
    Agrees (fromGraph g) A path t := by
  induction t generalizing path sink s with
  | var => trivial
  | lam b ih =>
    let start := (s.cell .lam).link sink (.port s.next 0)
    let body := emit A (path ++ [.body]) (.port s.next 2) start b
    have sub : ContainsBuilder g body.1 := prior inside (Compiler.CompiledForks.bind_extends ..)
    have st : ContainsBuilder g start := prior sub (Compiler.CompiledForks.emit_extends ..)
    have tag := label_of_mem reg (st.nodes (s.next,.lam) (by simp [start,Builder.cell,Builder.link]))
    have wire := mate_of_wire reg (st.wires (sink,.port s.next 0) (by simp [start,Builder.link]))
    have step : view g sink = .abstraction s.next := by simp only [view,wire,tag]; rfl
    exact ih _ _ _ (by rw [snoc here]; simp [child,step]) sub
  | app f x hf hx =>
    let tag : Tag := if A path then .app else .lapp
    let fn := Endpoint.port s.next (if A path then 0 else 2)
    let target := Endpoint.port s.next (if A path then 2 else 0)
    let start := (s.cell tag).link sink target
    let left := emit A (path ++ [.fn]) fn start f
    have sub : ContainsBuilder g left.1 := prior inside (Compiler.CompiledForks.emit_extends ..)
    have st : ContainsBuilder g start := prior sub (Compiler.CompiledForks.emit_extends ..)
    have tagged := label_of_mem reg (st.nodes (s.next,tag) (by simp [start,Builder.cell,Builder.link]))
    have wire := mate_of_wire reg (st.wires (sink,target) (by simp [start,Builder.link]))
    have step : view g sink = .application fn (.port s.next 1) := by
      cases bit : A path <;> simp only [target,tag,fn,bit,Bool.false_eq_true,↓reduceIte] at wire tagged ⊢ <;>
        simp only [view,wire,tagged] <;> rfl
    refine ⟨?_, hf _ _ _ (by rw [snoc here]; simp [child,step]) sub,
      hx _ _ _ (by rw [snoc here]; simp [child,step]) inside⟩
    simp only [fromGraph,here,Option.any_some,step]
    cases bit : A path <;> simp [fn,bit]

theorem agrees (A : Placement) (closed : t.Closed) :
    Agrees (fromGraph (compileRoot A t)) A [] t := by
  let g := compileRoot A t
  let seed : Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩
  have reg := Regular.of_wellFormed (compileRoot_wellFormed A t closed)
  have ext := Compiler.CompiledForks.emit_extends A [] (.port 0 0) seed t
  have tag := label_of_mem reg (show (0,.nfrcNeg) ∈ g.nodes from List.mem_reverse.mpr (ext.nodes (by simp [seed])))
  have wire := mate_of_wire reg (show g.HasWire (.pin 0) (.port 0 1) from .inl (List.mem_reverse.mpr (ext.wires (by simp [seed]))))
  exact compiled_agrees t A g reg [] (.port 0 0) seed (by simp [g,focus,entry,wire,tag,guard])
    ⟨fun _ h => List.mem_reverse.mpr h,fun _ h => .inl (List.mem_reverse.mpr h)⟩

theorem agrees_of_steps (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    Agrees (placement r) A [] t := by
  simpa only [placement,RefState.initialNet_of_steps pre] using agrees A closed

theorem emit_eq {A B : Placement} (t : Term) (path sink) (s : Builder) (ok : Agrees A B path t) :
    emit A path sink s t = emit B path sink s t := by
  induction t generalizing path sink s with
  | var => rfl
  | lam b ih => simp only [emit,ih _ _ _ ok]
  | app f x hf hx => simp only [emit,ok.1,hf _ _ _ ok.2.1,hx _ _ _ ok.2.2]

theorem compile_recovered (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    compileRoot (placement r) t = r.initialNet := by
  rw [RefState.initialNet_of_steps pre]
  simp only [compileRoot,rootFragment,emit_eq t _ _ _ (agrees_of_steps closed pre)]

private theorem locations_eq {A B : Placement} (t : Term) (path sink) (s : Builder) (i : Nat) (ok : Agrees A B path t) :
    useLocations A path sink s i t = useLocations B path sink s i t := by
  induction t generalizing path sink s i with
  | var => rfl
  | lam b ih => simp only [useLocations,ih _ _ _ _ ok]
  | app f x hf hx => simp only [useLocations,ok.1,emit_eq _ _ _ _ ok.2.1,hf _ _ _ _ ok.2.1,hx _ _ _ _ ok.2.2]

private theorem lookup_eq {A B : Placement} (t : Term) (n : Nat) (path sink) (s : Builder) (ok : Agrees A B path t) :
    lookup A n path sink s t = lookup B n path sink s t := by
  induction t generalizing path sink s with
  | var => rfl
  | lam b ih =>
    have body : Agrees A B (path ++ [.body]) b := ok
    simp only [lookup,emit_eq (.lam b) path sink s ok,emit_eq b _ _ _ body,
      locations_eq b _ _ _ _ body,ih _ _ _ body]
  | app f x hf hx => simp only [lookup,ok.1,emit_eq _ _ _ _ ok.2.1,hf _ _ _ ok.2.1,hx _ _ _ ok.2.2]

def fork? (r : RefState) (n : Nat) := r.source?.bind (fun t => rootLookup (placement r) t n)

/-- Recover the entire original fork record, including actual leaf endpoints,
    rather than only the binder or the two lists of source addresses. -/
theorem fork_of_steps (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) (n : Nat) :
    fork? r n = rootLookup A t n := by
  simp only [fork?,RefState.source_of_steps closed pre,Option.bind_some]
  exact lookup_eq t _ _ _ _ (agrees_of_steps closed pre)

theorem fork_domain (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) (n : Nat) :
    (fork? r n).isSome ↔ (n,.dupNeg) ∈ r.initialNet.nodes := by
  rw [fork_of_steps closed pre,RefState.initialNet_of_steps pre]
  exact Compiler.CompiledForks.rootLookup_domain A t n

theorem fork_valid (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (live : (n,.dupNeg) ∈ r.initialNet.nodes) :
    ∃ d, fork? r n = some d ∧ Compiler.CompiledForks.Valid t
      ⟨r.initialNet.nextId,r.initialNet.nodes,r.initialNet.wires⟩ n d := by
  rw [fork_of_steps closed pre,RefState.initialNet_of_steps pre]
  rw [RefState.initialNet_of_steps pre] at live
  exact Compiler.CompiledForks.compileRoot_fork A t n live

end S8S10.PortOrigin.SourcePlacementRecovery
