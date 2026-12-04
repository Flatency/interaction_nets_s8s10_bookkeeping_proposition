import S8S10.GroupedResidualOrigins
import S8S10.GroupedResidualLamping

namespace S8S10.PortOrigin.EagerBodySources

open Development (Mark Marked)
open Source (Addr)
open FiniteSourceHistory (initial run)
open VariablePortReference (owner)
open GroupedResidualSource (rowTicket colTicket captured rowPath snapshot)
open GroupedResidualOrigins (earlyCaptured earlyState)
open FanJointWitness (Cells)
open CheckpointCopyWords (fromWord)

/-- Identify both endpoint ancestors of this current wire in the saved
    checkpoint, keeping all copy addresses. -/
def parents (s : Marked) (wire : Mark × Mark) : Option (Mark × Mark) := do
  return (← fromWord s wire.1,← fromWord s wire.2)

def intersect (s : Marked) (positive current : Option (List (Mark × Mark))) : Option (List (Mark × Mark)) := do
  let source ← positive
  let candidates ← current
  return candidates.filter fun wire => (parents s wire).any source.contains

/-- Owner and gate are two tickets on the *same* physical positive arm.
    Its earlier binder-to-gate wires are intersected with the current
    negative body's wires by the actual ancestors of both endpoints. -/
def combine (s : Marked) (gateWires bodyWires : Cells) : Cells := fun i j =>
  intersect s (gateWires i i) (bodyWires i j)

def cells (s u : Marked) (positive gate negative : Bool → Mark) : Cells :=
  combine s (GroupedResidualSource.cells s positive gate) (GroupedResidualSource.cells u positive negative)

theorem entry (read : cells s u pos gate neg i j = some ws) (mem : (x,b) ∈ ws) :
    b = pos i ∧ owner u x = some b ∧ (∃ p obj, GroupedResidualSource.lambdaBody u (neg j) = some (p,obj) ∧
        VariableCopyBirth.Var obj x) ∧ ∃ earlier, parents s (x,b) = some (earlier,b) ∧ owner s earlier = some b ∧
        ∃ p obj, GroupedResidualSource.lambdaBody s (gate i) = some (p,obj) ∧ VariableCopyBirth.Var obj earlier := by
  obtain ⟨prior,atOld,tail⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨now_,atNew,last⟩ := Option.bind_eq_some_iff.mp tail
  cases last
  obtain ⟨new_,parent⟩ := List.mem_filter.mp mem
  obtain ⟨⟨v,a⟩,back,match_⟩ := (Option.any_eq_true ..).mp parent
  obtain ⟨ba,bound,current⟩ := (GroupedResidualSource.member atNew).mp new_
  obtain ⟨aa,old,earlier⟩ := (GroupedResidualSource.member atOld).mp (List.contains_iff_mem.mp match_)
  cases aa.trans ba.symm
  exact ⟨ba,bound,current,_,back,old,earlier⟩

/-- Each stored ancestor pair is a source residual wire, obtained by
    replaying an arbitrary legal suffix with fresh checkpoint addresses. -/
theorem residual_wire (start : run (initial t) pre = some s) (suffix_ : run s delay = some u)
    (read : cells s u pos gate neg i j = some ws) (mem : (x,b) ∈ ws) :
    ∃ x₀ v a, RepeatedSource.markAt u v = some x ∧ RepeatedSource.markAt u a = some b ∧
      CheckpointPortDescendants.edge s delay x₀ b v a ∧
      ∃ p obj, GroupedResidualSource.lambdaBody s (gate i) = some (p,obj) ∧ VariableCopyBirth.Var obj x₀ := by
  obtain ⟨_,edge,_,old,parent,_,inGate⟩ := entry read mem
  have end_ : run (initial t) (pre ++ delay) = some u := by simp [FiniteSourceHistory.run_append,start,suffix_]
  obtain ⟨v,a,atV,atB,bind⟩ := (VariablePortReference.owner_iff end_).mp edge
  obtain ⟨l,lv,t1⟩ := Option.bind_eq_some_iff.mp parent
  obtain ⟨r,lb,t2⟩ := Option.bind_eq_some_iff.mp t1
  cases t2
  exact ⟨_,v,a,atV,atB,(CheckpointPortDescendants.edge_iff suffix_).mpr
    ⟨bind,(CheckpointCopyWords.same_ancestor start suffix_ atV).symm.trans lv,
      (CheckpointCopyWords.same_ancestor start suffix_ atB).symm.trans lb⟩,inGate⟩

/-- Taking the intersection can never add a wire absent in the current
    binder/body observation, even when the saved gate has disappeared. -/
theorem subset (yes : BindingChoice.binding (cells s u pos gate neg) i j) :
    BindingChoice.binding (GroupedResidualSource.cells u pos neg) i j := by
  obtain ⟨ws,read,nonempty⟩ := (Option.any_eq_true ..).mp yes
  obtain ⟨prior,_,tail⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨now_,hit,last⟩ := Option.bind_eq_some_iff.mp tail
  cases last
  simp at nonempty
  obtain ⟨v,a,mem,_⟩ := nonempty
  have non : now_.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_,mem⟩
  exact (Option.any_eq_true ..).mpr ⟨now_,hit,by simpa using non⟩

theorem off (ran : run (initial t) ps = some u) (ne : i ≠ j) :
    ¬ BindingChoice.binding (cells s u rowTicket gate rowTicket) i j := by
  intro yes
  have order := GroupedResidualSource.comparable ran (subset yes)
  have apart : ¬ (MarkedScopeOrder.path (rowTicket i) <+: MarkedScopeOrder.path (rowTicket j) ∨
      MarkedScopeOrder.path (rowTicket j) <+: MarkedScopeOrder.path (rowTicket i)) := by
    cases i <;> cases j <;> first | contradiction | decide +kernel
  exact apart order

/-- These eager ports fix both the original variable and the complete
    dynamic row binder. The saved gate identifies the inner copy even
    when the current negative port is the entire outer lambda body. -/
theorem origins (start : run (initial GroupedSelfLive.src) pre = some s) (suffix_ : run s delay = some u)
    (read : cells s u rowTicket (colTicket side) rowTicket i j = some ws) (mem : (x,b) ∈ ws) :
    i = j ∧ x.origin = GroupedResidualSource.variableOrigin ∧ b = rowTicket j ∧
      ∃ prior, prior.origin = GroupedResidualSource.variableOrigin ∧ parents s (x,b) = some (prior,b) ∧
        ∃ p obj, GroupedResidualSource.lambdaBody s (colTicket side j) = some (p,obj) ∧ VariableCopyBirth.Var obj prior := by
  have end_ : run (initial GroupedSelfLive.src) (pre ++ delay) = some u := by simp [FiniteSourceHistory.run_append,start,suffix_]
  have yes : BindingChoice.binding (cells s u rowTicket (colTicket side) rowTicket) i j :=
    (Option.any_eq_true ..).mpr ⟨ws,read,by simpa using List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_,mem⟩⟩
  have eq : i = j := Classical.byContradiction fun ne => off end_ ne yes
  subst i
  obtain ⟨rfl,wire,_,prior,parent,old,gate⟩ := entry read mem
  have original {v : Mark} {ps : List Addr} {a : Marked} (run_ : run (initial GroupedSelfLive.src) ps = some a)
      (edge : owner a v = some (rowTicket j)) : v.origin = GroupedResidualSource.variableOrigin := by
    have lex := FirstForkUnused.original GroupedSelfLive.closed run_ edge
    have mem := ((UniqueSourceUse.uses GroupedSelfLive.src (rowTicket j).origin).2 v.origin).mpr lex
    exact List.mem_singleton.mp (show v.origin ∈ [GroupedResidualSource.variableOrigin] from mem)
  exact ⟨rfl,original end_ wire,rfl,prior,original start old,parent,gate⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 9000000

theorem late (b i j : Bool) : cells snapshot snapshot rowTicket (colTicket b) rowTicket i j =
    some (if i = j then [(captured b i,rowTicket i)] else []) := by
  cases b <;> cases i <;> cases j <;> decide +kernel

theorem early (b i j : Bool) : cells earlyState earlyState rowTicket (colTicket b) rowTicket i j =
    some (if i = j then [(earlyCaptured b i,rowTicket i)] else []) := by
  cases b <;> cases i <;> cases j <;> decide +kernel

/-- Before the two remaining beta contractions a read of the whole
    current body also sees the variable from the other gate copy. -/
theorem whole_body (i : Bool) : GroupedResidualSource.cells snapshot rowTicket rowTicket i i =
    some [(captured false i,rowTicket i),(captured true i,rowTicket i)] := by
  cases i <;> decide +kernel

def eraseScript := [rowPath false ++ [.body],rowPath true ++ [.body]]
def erased := (run snapshot eraseScript).get (by decide +kernel)
theorem erased_ran : run snapshot eraseScript = some erased := (Option.some_get _).symm

theorem old_shell_gone (b i : Bool) : GroupedResidualSource.lambdaBody erased (colTicket b i) = none := by
  cases b <;> cases i <;> decide +kernel

/-- Both gate lambdas disappear when their application fires. Its
    function body keeps the selected variable. The argument copy loses
    every descendant even though the surrounding lambda body still has
    an occurrence of the same original variable bound to the same binder. -/
theorem after_erasure (b i j : Bool) : cells snapshot erased rowTicket (colTicket b) rowTicket i j =
    some (if i = j ∧ b = false then [(captured false i,rowTicket i)] else []) := by
  cases b <;> cases i <;> cases j <;> decide +kernel

theorem erased_whole (j : Bool) : GroupedResidualSource.cells erased rowTicket rowTicket j j =
    some [(captured false j,rowTicket j)] := by cases j <;> decide +kernel

def shut := (run (initial GroupedSelfLive.src) GroupedSelfLive.prefix_).get (by decide +kernel)
def openFour := [GroupedSelfLive.cut false false,GroupedSelfLive.cut true true,
  GroupedSelfLive.cut false true,GroupedSelfLive.cut true false]

theorem open_ran : run (initial GroupedSelfLive.src) GroupedSelfLive.prefix_ = some shut ∧
    run shut openFour = some snapshot := ⟨(Option.some_get _).symm,by decide +kernel⟩

/-- Before its beta the gate's lambda body contains a variable of the
    gate function, while the outer variable is still in the argument.
    A later outer wire cannot be attributed to that earlier gate body. -/
theorem before_opening (b i j : Bool) : cells shut snapshot rowTicket (colTicket b) rowTicket i j = some [] := by
  cases b <;> cases i <;> cases j <;> decide +kernel

open LampingProjection (encode AccessBinds)
open LampingCheckpointWires (seed after)
open GroupedResidualLamping (readCells)

/-- Both local reads use bindings seeded by the original input graph.
    Their occurrences are joined only by the two recovered endpoint
    ancestors at this particular checkpoint. -/
def GraphCells (t : Term) (pre delay : List Addr) (s u : Marked)
    (positive gate negative : Bool → Mark) (w : Cells) : Prop :=
  ∃ source current, GroupedResidualLamping.GraphCells t pre s positive gate source ∧
    GroupedResidualLamping.GraphCells t (pre ++ delay) u positive negative current ∧
    w = combine s source current

theorem graph_iff (ct : t.Closed) (start : run (initial t) pre = some s) (suffix_ : run s delay = some u) :
    GraphCells t pre delay s u positive gate negative w ↔ w = cells s u positive gate negative := by
  have end_ : run (initial t) (pre ++ delay) = some u := by simp [FiniteSourceHistory.run_append,start,suffix_]
  simp [GraphCells,GroupedResidualLamping.graph_iff ct start,GroupedResidualLamping.graph_iff ct end_,cells]

/-- One finite upstream graph trace supplies the same binding checkpoint
    for the choice of an earlier gate exposure and its later body read.
    Both ordinary source continuations are unrestricted. -/
theorem projected (ct : t.Closed)
    (g : Lamping.AG.ActualNet (Lamping.AG.Boundary (Lamping.Lambda.Labelled.initLabels (encode t)).erase))
    (trace : Lamping.AG.GraphTrace (Lamping.AG.ActualNet.initial _) g steps) :
    ∃ ps base, run (initial t) ps = some base ∧ ∀ pre s, run base pre = some s → ∀ delay u, run s delay = some u →
      ∀ positive gate negative,
      combine s (readCells (after (seed base (AccessBinds g.net (.inl ()))) base pre) s positive gate)
        (readCells (after (seed base (AccessBinds g.net (.inl ()))) base (pre ++ delay)) u positive negative) =
        cells s u positive gate negative := by
  obtain ⟨ps,base,ran,all_⟩ := GroupedResidualLamping.projected ct g trace
  refine ⟨ps,base,ran,fun pre s now_ delay u suffix_ p c n => ?_⟩
  have end_ : run base (pre ++ delay) = some u := by simp [FiniteSourceHistory.run_append,now_,suffix_]
  rw [all_ pre s now_ p c,all_ (pre ++ delay) u end_ p n]
  rfl

end S8S10.PortOrigin.EagerBodySources
