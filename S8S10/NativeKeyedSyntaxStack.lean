import S8S10.NativeKeyedStackEffects
import S8S10.NativeKeyedCopiedOperand

namespace S8S10.PortOrigin.NativeKeyedSyntaxStack
open NativeBalancedFanRead (rawMove rawRead action)
open NativeKeyedStackEffects (editAt PathEdits Child)
open NativeKeyedBodyHeads (Descends)
open FanNativeWires (Regular)
open Compiler (SyntaxAt BinderReadPath)

/-- A key's negative fronts lead to application results, not variable-use
chains. This is a local physical/producer invariant, independent of a
chosen read tree, fuel, contexts, or target readback. -/
def AppFronts (g : Net Tag) (key : Nat → Tag → K) (name : K) : Prop :=
  ∀ n, (n,.dupNeg) ∈ g.nodes → key n .dupNeg = name →
    ∃ a, (a,.app) ∈ g.nodes ∧ g.HasWire (.port n 0) (.port a 2)

private theorem layer [DecidableEq K] (key : Nat → Tag → K)
    (reg : Regular g) (wire : g.HasWire e (.port n slot)) (node : (n,tag) ∈ g.nodes) :
    rawMove g key e ctx = action (some (tag,key n tag)) n slot ctx := by
  simp only [rawMove,ReadbackSockets.mate_of_wire reg wire,
    ReadbackSockets.label_of_mem reg node,Option.map_some]

private theorem edits [DecidableEq K] (key : Nat → Tag → K)
    (reg : Regular g) (wire : g.HasWire e (.port n slot)) (node : (n,tag) ∈ g.nodes) :
    editAt g key name e ctx =
      match tag,slot with
      | .dupNeg,1 => if name = key n .dupNeg then some (.push false) else none
      | .dupNeg,2 => if name = key n .dupNeg then some (.push true) else none
      | .dupPos,0 => if name = key n .dupPos then (ctx name).head?.map NativeKeyedStackEffects.Edit.pop else none
      | _,_ => none := by
  simp only [editAt,ReadbackSockets.mate_of_wire reg wire,ReadbackSockets.label_of_mem reg node]
  cases tag <;> rcases slot with _|_|_|slot <;> rfl

/-- An actual compiler binder path cannot start at an APP result wire.
Only unique wiring and resident tags are used; no reachability axiom. -/
theorem binder_not_app (reg : Regular g) (path : BinderReadPath g e (.port owner 1))
    (_ownerTag : (owner,.lam) ∈ g.nodes) (appTag : (a,.app) ∈ g.nodes)
    (wire : g.HasWire e (.port a 2)) : False := by
  cases path with
  | direct bound =>
    have eq := Option.some.inj ((ReadbackSockets.mate_of_wire reg wire).symm.trans
      (ReadbackSockets.mate_of_wire reg bound))
    cases eq
  | via bound aux fan rest =>
    have eq := Option.some.inj ((ReadbackSockets.mate_of_wire reg wire).symm.trans
      (ReadbackSockets.mate_of_wire reg bound))
    cases eq
    have bad := reg.tag_eq appTag fan
    cases bad

/-- Intermediate variable-chain cursors are included, so the invariant
is closed under the real reader's transparent fan steps. -/
def Cursor (g : Net Tag) (e : Endpoint) : Prop :=
  (∃ env t, SyntaxAt g env e t) ∨
  (∃ owner, (owner,.lam) ∈ g.nodes ∧ BinderReadPath g e (.port owner 1))

private theorem binder_layer [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (barrier : AppFronts g key name)
    (path : BinderReadPath g e (.port owner 1)) (ownerTag : (owner,.lam) ∈ g.nodes)
    (ctx : FanContext.Context K) :
    editAt g key name e ctx = none ∧
      ∀ q, Child (rawMove g key e ctx).1 q → Cursor g q := by
  cases path with
  | direct wire =>
    refine ⟨edits key reg wire ownerTag,?_⟩
    intro q child
    rw [layer key reg wire ownerTag] at child
    cases child
  | @via sink source id slot wire aux fan rest =>
    have different : name ≠ key id .dupNeg := by
      intro eq
      obtain ⟨a,app,w⟩ := barrier id fan eq.symm
      exact binder_not_app reg rest ownerTag app w
    rcases aux with rfl | rfl
    all_goals
      refine ⟨by rw [edits key reg wire fan]; simp [different],?_⟩
      intro q child
      rw [layer key reg wire fan] at child
      cases child
      exact .inr ⟨owner,ownerTag,rest⟩

theorem cursor_layer [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (barrier : AppFronts g key name) (cursor : Cursor g e)
    (ctx : FanContext.Context K) :
    editAt g key name e ctx = none ∧
      ∀ q, Child (rawMove g key e ctx).1 q → Cursor g q := by
  rcases cursor with ⟨env,t,tree⟩ | ⟨owner,tag,path⟩
  · cases tree with
    | var distinct lookup tag bound => exact binder_layer reg barrier bound tag ctx
    | lam tag wire body =>
      refine ⟨edits key reg wire tag,?_⟩
      intro q child
      rw [layer key reg wire tag] at child
      cases child
      exact .inl ⟨_,_,body⟩
    | app tag wire fn arg =>
      refine ⟨edits key reg wire tag,?_⟩
      intro q child
      rw [layer key reg wire tag] at child
      cases child
      · exact .inl ⟨_,_,fn⟩
      · exact .inl ⟨_,_,arg⟩
    | lapp tag wire fn arg =>
      refine ⟨edits key reg wire tag,?_⟩
      intro q child
      rw [layer key reg wire tag] at child
      cases child
      · exact .inl ⟨_,_,fn⟩
      · exact .inl ⟨_,_,arg⟩
  · exact binder_layer reg barrier path tag ctx

private theorem step_cursor [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (barrier : AppFronts g key name) (cursor : Cursor g e)
    (view : rawMove g key e ctx = (v,next)) (child : Child v q) :
    editAt g key name e ctx = none ∧ Cursor g q := by
  have h := cursor_layer reg barrier cursor ctx
  exact ⟨h.1,h.2 q (by rw [view]; exact child)⟩

/-- Every finite actual descendant path has *no edits* at the protected
producer, derived from physical APP fronts and compiler syntax structure.
The body may have arbitrary lambda/application structure and sharing. -/
theorem path_silent [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (barrier : AppFronts g key name) (cursor : Cursor g e)
    (path : Descends (rawMove g key) env ctx e finalEnv finalCtx target) :
    PathEdits g key name ctx e finalCtx target [] := by
  induction path with
  | here => exact .here
  | lam view tail ih =>
    have h := step_cursor reg barrier cursor view Child.lam
    have sub := h.2
    simpa only [h.1,Option.toList_none,List.nil_append] using
      PathEdits.next view Child.lam (ih sub)
  | fn view tail ih =>
    have h := step_cursor reg barrier cursor view Child.fn
    have sub := h.2
    simpa only [h.1,Option.toList_none,List.nil_append] using
      PathEdits.next view Child.fn (ih sub)
  | arg view tail ih =>
    have h := step_cursor reg barrier cursor view Child.arg
    have sub := h.2
    simpa only [h.1,Option.toList_none,List.nil_append] using
      PathEdits.next view Child.arg (ih sub)
  | follow view tail ih =>
    have h := step_cursor reg barrier cursor view Child.follow
    have sub := h.2
    simpa only [h.1,Option.toList_none,List.nil_append] using
      PathEdits.next view Child.follow (ih sub)

/-- Combine the derived path effect with the real argument's finite
demand. Unlike a uniform preservation premise, all tested-key path
conditions are proved here from the physical barrier and SyntaxAt. -/
theorem compatible [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (barrier : AppFronts g key name)
    (tree : SyntaxAt g syntaxEnv body t)
    (path : Descends (rawMove g key) env ctx body finalEnv finalCtx target)
    (only : ∀ k, k ≠ name → NativeKeyedPrefixDemand.demand g key fuel ctx argument k = 0) :
    NativeKeyedBetaBody.Compatible (rawMove g key) fuel ctx finalCtx argument := by
  apply NativeKeyedStackEffects.compatible_of_uniform
  intro k
  by_cases eq : k = name
  · subst k
    exact ⟨[],⟨[],[]⟩,path_silent reg barrier (.inl ⟨_,_,tree⟩) path,rfl,by simp⟩
  · obtain ⟨es,edits⟩ := NativeKeyedStackEffects.of_descendant path k
    obtain ⟨effect,tail,norm,_,_⟩ := (NativeKeyedStackEffects.run_iff es _ _).mp edits.exact
    exact ⟨es,effect,edits,norm,by simp [only k eq]⟩

/-- Installed copied-owner operands depend only on the front key's
stack, irrespective of all other incoming stacks and any duplicate owners. -/
theorem operand_compatible [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (use : g.HasWire e (.port p 1))
    (entry : FanNativeWires.route .lam p n g.nextId e = some z)
    (same : left (key (g.nextId+2) .dupPos) = right (key (g.nextId+2) .dupPos))
    (fuel : Nat) :
    NativeKeyedBetaBody.Compatible (rawMove (NativeKeyedCopiedOperand.output g p n) key)
      fuel left right z := by
  obtain ⟨first,second⟩ := NativeKeyedCopiedOperand.layers (key := key) wf live use entry left
  have first' := (NativeKeyedCopiedOperand.layers (key := key) wf live use entry right).1
  cases fuel with
  | zero => trivial
  | succ fuel =>
    cases stack : left (key (g.nextId+2) .dupPos) with
    | nil => simp [NativeKeyedBetaBody.Compatible,first,first',action,←same,stack]
    | cons bit tail =>
      simp only [NativeKeyedBetaBody.Compatible,first,first',action,←same,stack]
      refine ⟨trivial,?_⟩
      cases fuel with
      | zero => trivial
      | succ fuel => simp [NativeKeyedBetaBody.Compatible,second]

/-- Derive the argument's finite demand support from the real installed
operand and its successful old read; no empty-stack read is used. -/
theorem operand_demand [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (use : g.HasWire e (.port p 1))
    (entry : FanNativeWires.route .lam p n g.nextId e = some z)
    (hit : rawRead (NativeKeyedCopiedOperand.output g p n) key fuel env ctx z = some a)
    (different : other ≠ key (g.nextId+2) .dupPos) :
    NativeKeyedPrefixDemand.demand (NativeKeyedCopiedOperand.output g p n) key fuel ctx z other = 0 := by
  let sparse : FanContext.Context K := fun k => if k = key (g.nextId+2) .dupPos then ctx k else []
  have same : ctx (key (g.nextId+2) .dupPos) = sparse (key (g.nextId+2) .dupPos) := by simp [sparse]
  have comp := operand_compatible wf live use entry same fuel
  have read := NativeKeyedBetaBody.compatible_read comp hit
  have bound := NativeKeyedPrefixDemand.requires_present_bits read other
  rw [←NativeKeyedPrefixDemand.demand_congr comp] at bound
  simp only [sparse,if_neg different,List.length_nil] at bound
  exact Nat.le_zero.mp bound

/-- A whole structural body class: SyntaxAt plus physical APP-front
separation suffices for every actual descendant, with no per-use key
agreement or stack-edit premise and no target read. -/
theorem copied_body_compatible [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (use : g.HasWire e (.port p 1))
    (entry : FanNativeWires.route .lam p n g.nextId e = some z)
    (barrier : AppFronts (NativeKeyedCopiedOperand.output g p n) key (key (g.nextId+2) .dupPos))
    (tree : SyntaxAt (NativeKeyedCopiedOperand.output g p n) syntaxEnv body t)
    (hit : rawRead (NativeKeyedCopiedOperand.output g p n) key fuel argEnv ctx z = some a)
    (path : Descends (rawMove (NativeKeyedCopiedOperand.output g p n) key)
      env ctx body finalEnv finalCtx target) :
    NativeKeyedBetaBody.Compatible (rawMove (NativeKeyedCopiedOperand.output g p n) key)
      fuel ctx finalCtx z := by
  have after := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (NativeKeyedCopiedOperand.native_patch false)))
  exact compatible after barrier tree path (fun k neq => operand_demand wf live use entry hit neq)

end S8S10.PortOrigin.NativeKeyedSyntaxStack
