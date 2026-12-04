import S8S10.LampingProjection
import Lamping.Lamping.ReadbackActualAccessAt
import Lamping.Lamping.MatchingVariableAccess

namespace S8S10.PortOrigin.LampingBindingCursor

open Lamping Graph AG Readback Readback.OccurrenceData
open LampingProjection (encode direction address)
open Source (Addr)

variable {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
variable {g : Graph.Net signature N B W} {root : B}

private theorem back (v : Addr) : address (v.map direction) = v := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b <;> exact congrArg (_ :: ·) ih

private theorem forth (p : Lambda.Path) : (address p).map direction = p := by
  induction p with
  | nil => rfl
  | cons d p ih => cases d <;> exact congrArg (_ :: ·) ih

private theorem body_count (p : Lambda.Path) : (address p).count .body = Lambda.binderDepth p := by
  induction p with
  | nil => rfl
  | cons d p ih => cases d <;> simp_all [address,LampingProjection.branch,Lambda.binderDepth]

/-- The two rooted accesses bound a literal binding loop at the same
    physical lambda, with one labelling shared at the body departure. -/
def LexicalLoop (g : Graph.Net signature N B W) (root : B) (v owner : Addr)
    (edges : List (AG.Endpoint g)) : Prop :=
  ∃ (leaf parent : RootAccess g root) (a b c : Context)
    (loop : BindingLoop g edges b c) (ctx : Port (g.label loop.binder).sort),
    accessWord g leaf.val = v.map direction ∧ accessWord g parent.val = owner.map direction ∧
    leaf.val = parent.val ++ edges ∧ HEq ctx (Sum.inl () : Port (.op .lam)) ∧
    parent.val.getLast? = some (g.wire (.inl ⟨loop.binder,ctx⟩)) ∧
    Labelling g parent.val a b ∧ Observes g leaf.val (.var (Lambda.binderDepth (accessWord g edges))) ∧
    v = owner ++ .body :: address (accessWord g edges)

theorem binding_iff (matching : Matches g root (encode t)) :
    Source.binderAt t v = some owner ↔ ∃ edges, LexicalLoop g root v owner edges := by
  constructor
  · intro bound
    obtain ⟨leaf,rest,split,word,seen⟩ := (LampingProjection.accessBinds_iff _ _ matching).mpr bound
    obtain ⟨body,q,split',atOwner,atVar⟩ := LexicalSubterm.binder_iff.mp bound
    have atLeaf : Source.subtermAt t v = some (.var (q.count .body)) := by
      rw [split',LampingProjection.descend atOwner]
      exact atVar
    have lookup : Lambda.subtermAt (encode t) (accessWord g leaf.val) = some (.var (q.count .body)) := by
      rw [word,LampingProjection.lookup,atLeaf]; rfl
    obtain ⟨parent,edges,a,b,c,loop,ctx,_,parts,role,last,labels,_,words,depth⟩ :=
      matching.variable_binding_access leaf lookup
    have divide : v = address (accessWord g parent.val) ++ .body :: address (accessWord g edges) := by
      have both := congrArg address (word.symm.trans words)
      rw [back] at both
      simpa [address,List.map_append,LampingProjection.branch] using both
    have parentBound := (LampingProjection.variable_owner atLeaf).mpr
      ⟨_,divide,(body_count _).trans depth.symm⟩
    have eq := Option.some.inj (parentBound.symm.trans bound)
    have actual : Observes g leaf.val (.var (q.count .body)) := by
      obtain ⟨f,corr,_⟩ := matching
      obtain ⟨pos,node,found,obs⟩ := corr leaf
      rw [← pos,lookup] at found
      cases found
      exact obs
    exact ⟨edges,leaf,parent,a,b,c,loop,ctx,word,eq ▸ (forth _).symm,parts,role,last,labels,
      depth ▸ actual,eq ▸ divide⟩
  · rintro ⟨edges,leaf,parent,a,b,c,loop,ctx,word,_,_,_,_,_,seen,split⟩
    exact (LampingProjection.accessBinds_iff _ _ matching).mp
      ⟨leaf,address (accessWord g edges),split,word,body_count _ ▸ seen⟩

theorem loop_unique (matching : Matches g root (encode t))
    (left : LexicalLoop g root v owner first) (right : LexicalLoop g root v owner second) : first = second := by
  obtain ⟨l,p,_,_,_,_,_,lv,pv,parts,_⟩ := left
  obtain ⟨r,q,_,_,_,_,_,rv,qv,other,_⟩ := right
  cases matching.accessWord_injective (lv.trans rv.symm)
  cases matching.accessWord_injective (pv.trans qv.symm)
  exact List.append_cancel_left (parts.symm.trans other)

variable [DecidableEq N] [DecidableEq B] [DecidableEq W]

def pathAt (tree : Tree g) (v : Addr) : Option (List (AG.Endpoint g)) :=
  (tree.cursorAt (v.map direction)).map (fun cursor => cursor.2.path)

theorem path_iff (domain : ReadbackDomain g root) (matching : Matches g root term) :
    pathAt (readbackTree domain) v = some es ↔
    ∃ path : RootAccess g root, accessWord g path.val = v.map direction ∧ path.val = es := by
  have run := readbackTree_run domain
  constructor
  · rintro found
    obtain ⟨cursor,located,rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨Unbounded.initial_success_cursor_access _ run located,
      Unbounded.initial_success_cursor_word _ run located,rfl⟩
  · rintro ⟨path,word,rfl⟩
    have witness := matching
    obtain ⟨f,corr,_⟩ := witness
    obtain ⟨pos,node,atNode,_⟩ := corr path
    have target := (readbackTree_erase domain).trans (readback_eq_of_matches domain matching)
    have atTree := (readbackTree domain).nodeAt_erase (v.map direction)
    rw [target,← word,pos,atNode] at atTree
    obtain ⟨sub,located,_⟩ := Option.map_eq_some_iff.mp atTree
    have cursor : (readbackTree domain).cursorAt (v.map direction) = some sub.cursor := by
      rw [← word,pos,Tree.cursorAt,located]; rfl
    let actual := Unbounded.initial_success_cursor_access _ run cursor
    have equal : actual = path := matching.accessWord_injective
      ((Unbounded.initial_success_cursor_word _ run cursor).trans word.symm)
    exact Option.map_eq_some_iff.mpr ⟨_,cursor,congrArg Subtype.val equal⟩

/-- Read the two actual graph cursors and remove the binder access from the
    beginning of the variable access. The source address lookup is separate. -/
def between (tree : Tree g) (v owner : Addr) : Option (List (AG.Endpoint g)) := do
  let leaf ← pathAt tree v
  let parent ← pathAt tree owner
  return leaf.drop parent.length

theorem between_iff (domain : ReadbackDomain g root) (matching : Matches g root (encode t))
    (bound : Source.binderAt t v = some owner) :
    between (readbackTree domain) v owner = some edges ↔ LexicalLoop g root v owner edges := by
  obtain ⟨es,existsLoop⟩ := (binding_iff matching).mp bound
  have witness := existsLoop
  obtain ⟨leaf,parent,a,b,c,loop,ctx,word,ownerWord,parts,_⟩ := witness
  have leafPath := (path_iff domain matching).mpr ⟨leaf,word,rfl⟩
  have ownerPath := (path_iff domain matching).mpr ⟨parent,ownerWord,rfl⟩
  have computed : between (readbackTree domain) v owner = some es := by
    simp [between,leafPath,ownerPath,parts]
  exact ⟨fun h => Option.some.inj (computed.symm.trans h) ▸ existsLoop,
    fun h => loop_unique matching existsLoop h ▸ computed⟩

/-- The physical node at the end of a cursor path. The incoming port is
    deliberately forgotten here so the variable and binder can be compared. -/
def endNode (tree : Tree g) (v : Addr) : Option N := do
  let es ← pathAt tree v
  let last ← es.getLast?
  let .inl port := g.wire last | none
  return port.1

theorem same_physical_binder (domain : ReadbackDomain g root) (matching : Matches g root (encode t))
    (bound : Source.binderAt t v = some owner) :
    ∃ n, endNode (readbackTree domain) v = some n ∧ endNode (readbackTree domain) owner = some n := by
  obtain ⟨edges,leaf,parent,a,b,c,loop,ctx,word,ownerWord,parts,_,last,_⟩ := (binding_iff matching).mp bound
  have one := (path_iff domain matching).mpr ⟨leaf,word,rfl⟩
  have two := (path_iff domain matching).mpr ⟨parent,ownerWord,rfl⟩
  exact ⟨loop.binder,by simp [endNode,one,parts,List.getLast?_append,loop.finish,g.wire.involutive],
    by simp [endNode,two,last,g.wire.involutive]⟩

/-- Every finite AG trace from a closed source has an effective readback
    domain, even when the source has no normal form. -/
theorem trace_domain {s : Lambda.Term} (closed : Lambda.Closed s)
    {target : ActualNet (Boundary s)} (trace : GraphTrace (ActualNet.initial s) target schemas) :
    ReadbackDomain target.net (.inl ()) := by
  obtain ⟨u,_,inputs,matching⟩ := initial_trace_soundness s closed target _ trace
  exact ⟨inputs,initial_trace_transparency s closed target _ trace,u,matching⟩

end S8S10.PortOrigin.LampingBindingCursor
