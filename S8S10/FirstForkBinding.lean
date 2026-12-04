import S8S10.FirstForkSockets
import S8S10.DisjointSocketBindings

namespace S8S10.PortOrigin.FirstForkBinding

open Source (Addr subtermAt binderAt)
open Development (Mark Marked)
open FiniteSourceHistory (initial run step)
open Compiler.CompiledForks (Origin rootLookup)
open CompilerForkPath (arm)
open GroupedRequestOrigins (Request)
open GroupedRequestMachine (rootRequest)
open FirstForkSockets (ticket member)
open GroupedSocketBirth (axis)
open GroupedLambdaSockets (Sockets Shell unique At reports locate read cells)
open GroupedSocketDomain (Wire)
open LambdaSocketRows (scope Hit)
open RepeatedLocalHistory (subtree)

/-- An initial source contraction and the compiler fork of the lambda being applied. -/
structure Event (A : Placement) (t : Term) (id : Nat) (d : Origin) (q : Request)
    (cut inner : Addr) (actual payload : Term) (s : Marked) : Prop where
  fork : rootLookup A t id = some d
  req : rootRequest A t id = some q
  atFn : d.owner = cut ++ [.fn]
  redex : subtermAt t cut = some (.app (.lam d.body) actual)
  lam : subtermAt actual inner = some (.lam payload)
  fire : step (initial t) cut = some s

variable {id : Nat}
abbrev object (cut inner : Addr) := (cut ++ [Branch.arg]) ++ inner
abbrev sockets (q : Request) (cut inner : Addr) : Sockets :=
  let a := axis q (.source (object cut inner))
  ⟨a,a⟩

private theorem leaf_prefix (a : subtermAt b p = some (.var k))
    (c : subtermAt b v = some x) (h : p <+: v) : p = v := by
  obtain ⟨w,rfl⟩ := h
  rw [LampingProjection.descend a] at c
  cases w with
  | nil => simp
  | cons e w => cases e <;> cases c

private theorem apart (pp : subtermAt b p = some (.var k)) (vv : subtermAt b v = some (.var l))
    (cut inner : Addr) (pre : (cut ++ (p ++ inner)) <+: (cut ++ (v ++ inner))) : p = v := by
  have small : p ++ inner <+: v ++ inner := by
    obtain ⟨w,eq⟩ := pre
    exact ⟨w,List.append_cancel_left (by simpa only [List.append_assoc] using eq : cut ++ ((p ++ inner) ++ w) = _)⟩
  exact (List.prefix_or_prefix_of_prefix ((List.prefix_append p _).trans small) (List.prefix_append v inner)).elim
    (leaf_prefix pp vv) (fun h => (leaf_prefix vv pp h).symm)

variable (e : Event A t id d q cut inner actual payload s)
include e

theorem identify (hm : m ∈ (axis q (.source (object cut inner))).get i)
    (look : unique t s m [] = some sh) :
    ∃ p ∈ arm d i, m = ticket d (object cut inner) p ∧ sh.1 = cut ++ (p ++ inner) := by
  obtain ⟨p,hp,rfl⟩ := (member e.fork e.req).mp hm
  obtain ⟨_,hit⟩ := FirstForkSockets.shell e.fork e.req e.atFn e.redex e.lam e.fire hp
  exact ⟨p,hp,rfl,congrArg Prod.fst (Option.some.inj (look.symm.trans hit))⟩

theorem separate (i j : Bool) : DisjointSocketBindings.Separate t s (sockets q cut inner) i j := by
  intro p pm pos look n nm neg find
  obtain ⟨v,hv,eq,addr⟩ := identify e pm look
  obtain ⟨w,hw,eq'⟩ := (member e.fork e.req).mp nm
  rw [FirstForkSockets.scope_same (obj := object cut inner) (congrArg Mark.origin eq) (congrArg Mark.origin eq')] at find
  obtain ⟨b,found⟩ := FirstForkSockets.shell e.fork e.req e.atFn e.redex e.lam e.fire hw
  rw [eq',found] at find
  cases find
  rw [addr]
  by_cases same : v = w
  · exact Or.inl (by rw [same])
  · have leaf := CompiledForkCells.valid_arm (CompiledForkCells.valid_lookup e.fork)
    exact Or.inr ⟨fun pre => same (apart (leaf i v hv) (leaf j w hw) _ _ pre),
      fun pre => same (apart (leaf j w hw) (leaf i v hv) _ _ pre).symm⟩

/-- Every wire in these two native fronts stays inside one source copy. -/
theorem diagonal (hit : GroupedSocketDomain.Wire t s (sockets q cut inner) i j h) : i = j := by
  have ran : run (initial t) [cut] = some s := by simp [run,e.fire]
  obtain ⟨p,pm,pos,look,n,nm,neg,find,same,_⟩ := (DisjointSocketBindings.binding_iff ran (separate e i j)).mp hit
  obtain ⟨v,hv,eq,addr⟩ := identify e pm look
  obtain ⟨w,hw,eq'⟩ := (member e.fork e.req).mp nm
  rw [FirstForkSockets.scope_same (obj := object cut inner) (congrArg Mark.origin eq) (congrArg Mark.origin eq')] at find
  obtain ⟨b,found⟩ := FirstForkSockets.shell e.fork e.req e.atFn e.redex e.lam e.fire hw
  rw [eq',found] at find
  cases find
  have vw := List.append_cancel_right (List.append_cancel_left (addr.symm.trans same))
  subst w
  have dis := (CompiledForkCells.valid_lookup e.fork).separate
  cases i <;> cases j <;> first | rfl | exact (dis v hv hw).elim | exact (dis v hw hv).elim

private theorem bound_here (owned : subtermAt payload inside = some (.var (inside.count .body)))
    (hv : v ∈ arm d i) :
    binderAt s.erase ((cut ++ (v ++ inner)) ++ .body :: inside) = some (cut ++ (v ++ inner)) := by
  let b := CompiledForkBeta.stamp ((cut ++ [.fn]) ++ [.body]) d.body
  let a := CompiledForkBeta.stamp (cut ++ [.arg]) actual
  have marked := (CompiledForkBeta.initial_subtree t cut).trans (congrArg _ e.redex)
  change subtree (initial t) cut = some (.app ⟨cut,[]⟩ (.lam ⟨cut ++ [.fn],[]⟩ b) a) at marked
  have own : CopiedSourceBinder.Owns a.erase inner inside := by
    rw [show a.erase = actual from CompiledForkBeta.stamp_erase ..]
    exact ⟨_,e.lam,owned⟩
  have leaf : subtermAt b.erase v = some (.var (v.count .body)) := by
    rw [show b.erase = d.body from CompiledForkBeta.stamp_erase ..]
    exact CompiledForkCells.valid_arm (CompiledForkCells.valid_lookup e.fork) i v hv
  exact (SourceEventCells.lexical e.fire marked own leaf leaf).mpr rfl

theorem occupied (owned : subtermAt payload inside = some (.var (inside.count .body))) (i : Bool) :
    ∃ h, GroupedSocketDomain.Wire t s (sockets q cut inner) i i h := by
  have ran : run (initial t) [cut] = some s := by simp [run,e.fire]
  obtain ⟨v,hv⟩ := CompiledForkCells.populated (CompiledForkCells.valid_lookup e.fork) i
  let m := ticket d (object cut inner) v
  have mem : m ∈ (axis q (.source (object cut inner))).get i := (member e.fork e.req).mpr ⟨v,hv,rfl⟩
  obtain ⟨b,look⟩ := FirstForkSockets.shell e.fork e.req e.atFn e.redex e.lam e.fire hv
  have shape : subtree s (cut ++ (v ++ inner)) = some (.lam m b) :=
    (GroupedSocketDomain.shell_iff.mp (by rw [GroupedSocketDomain.unique_iff.mp look]; exact .head _)).2.1
  obtain ⟨body,p,eq,lam,leaf⟩ := LexicalSubterm.binder_iff.mp (bound_here e owned hv)
  have inBody : inside = p := (List.cons.inj (List.append_cancel_left eq)).2
  subst p
  rw [CompiledIdentityWindows.erased_subtree,shape] at lam
  cases Option.some.inj lam
  rw [CompiledIdentityWindows.erased_subtree] at leaf
  obtain ⟨z,atZ,hz⟩ := Option.map_eq_some_iff.mp leaf
  cases z with
  | app | lam => contradiction
  | var x k =>
    cases Term.var.inj hz
    let h : Hit := ⟨[.body] ++ inside,x,m⟩
    refine ⟨h,(DisjointSocketBindings.binding_iff ran (separate e i i)).mpr ?_⟩
    have sc : scope m m (cut ++ (v ++ inner)) = [] := FirstForkSockets.scope_same rfl rfl _
    have neg : unique t s m (scope m m (cut ++ (v ++ inner))) = some (cut ++ (v ++ inner),m,b) := by rw [sc]; exact look
    exact ⟨m,mem,_,look,m,mem,_,neg,rfl,rfl,inside,rfl,atZ⟩

end S8S10.PortOrigin.FirstForkBinding
