import S8S10.BodyReturnSourceCore

namespace S8S10.PortOrigin.MultiOwnerBodyReturn
open Development (Mark Marked)
open Source (Addr subtermAt binderAt)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial run)
open VariablePortReference (owner Covers observe observe?)

private theorem arm_use (h : m ∈ r.uses.get i) : m ∈ uses r := by
  cases i <;> simp_all [uses,Branches.get]

/-- The old and new binder are determined by the actual source beta, for a
body whose variable leaves all belong to its decoded object lambda. -/
theorem Window.owner_at_return (ran : run (initial t) ps = some s)
    (w : Window f s u) (owned : BodyReturnPorts.singleBinder f.body = true)
    (useIn : m ∈ uses f.row ++ uses f.col)
    (leaf : subtermAt f.body p = some (.var n)) :
    owner u (Lineage.inserted m (BodyReturnPorts.leafMark f.owner p)) =
      some (Lineage.inserted m f.owner) := by
  have use := List.all_eq_true.mp w.boundUses m useIn
  simp only [Bool.and_eq_true,beq_iff_eq] at use
  have leafMark := beq_iff_eq.mp (List.all_eq_true.mp w.leaves p
    ((BodyReturnPorts.mem_leaves ..).mpr ⟨n,leaf⟩))
  have oldLeaf : markAt w.arg (w.host ++ .body :: p) = some (BodyReturnPorts.leafMark f.owner p) :=
    (DynamicBinderPorts.under w.object _).trans leafMark
  have obj : subtermAt w.arg.erase w.host = some (.lam f.body) := by
    rw [CompiledIdentityWindows.erased_subtree,w.object]; simp [Marked.erase,w.shape]
  have bound := BodyReturnPorts.owner_of_leaf owned obj leaf
  have argAt : subtermAt s.erase (w.cut ++ [Branch.arg]) = some w.arg.erase := by
    simp [CompiledIdentityWindows.erased_subtree,CompiledIdentityWindows.subtree_append,w.redex,subtree]
  have old : binderAt s.erase (w.cut ++ .arg :: (w.host ++ .body :: p)) =
      some (w.cut ++ .arg :: w.host) := by
    simpa using (LexicalSubterm.under_iff argAt).mpr bound
  rw [VariablePortReference.owner_after_copy (FiniteSourceHistory.reach_of_run ran)
    w.step w.redex use.1 use.2 oldLeaf old,bound]
  have born := RepeatedLocalHistory.subtree_after_step w.step
  simp only [RepeatedLocalHistory.contractumAt,w.redex] at born
  rw [DynamicBinderPorts.under (b := Development.inst w.callerBody w.arg) born,
    Development.mark_after_inst _ _ _ _ m use.1 use.2]
  have atOwner : markAt w.arg w.host = some f.owner := by
    simpa using (DynamicBinderPorts.under w.object []).trans (show markAt (.lam f.owner w.objectBody) [] = _ from rfl)
  rw [atOwner]; rfl

/-- Both arm memberships are derived from the existing return-port enumerator.
No equality of keys or of unrelated request lists is used. -/
theorem Window.cell_at_return (ran : run (initial t) ps = some s)
    (w : Window f s u) (owned : BodyReturnPorts.singleBinder f.body = true)
    (row : m ∈ f.row.uses.get i) (col : m ∈ f.col.uses.get j)
    (leaf : subtermAt f.body p = some (.var n)) :
    (Lineage.inserted m (BodyReturnPorts.leafMark f.owner p),Lineage.inserted m f.owner)
      ∈ (ports f).cell u i j := by
  apply VariablePortReference.mem_cell.mpr
  refine ⟨?_,w.owner_at_return ran owned (List.mem_append_left _ (arm_use row)) leaf⟩
  cases i <;> cases j <;>
    exact ⟨mem_arm.mpr ⟨m,p,n,row,leaf,rfl⟩,mem_arm.mpr ⟨m,p,n,col,leaf,rfl⟩⟩

/-- Total report coverage is proved from the input window and body test. -/
theorem Window.covers_at_return (ran : run (initial t) ps = some s)
    (w : Window f s u) (owned : BodyReturnPorts.singleBinder f.body = true) :
    Covers (ports f) u := by
  intro x inside
  simp only [ports,VariablePortReference.Ports.all,List.mem_append] at inside
  have one {r} {i} (side : r = f.row ∨ r = f.col) (hit : x ∈ arm f r i) :
      (owner u x).isSome = true := by
    obtain ⟨m,p,n,hm,leaf,rfl⟩ := mem_arm.mp hit
    have both : m ∈ uses f.row ++ uses f.col := by
      rcases side with rfl | rfl
      · exact List.mem_append_left _ (arm_use hm)
      · exact List.mem_append_right _ (arm_use hm)
    rw [w.owner_at_return ran owned both leaf]; rfl
  rcases inside with ((h | h) | h) | h
  · exact one (.inl rfl) h
  · exact one (.inl rfl) h
  · exact one (.inr rfl) h
  · exact one (.inr rfl) h

theorem Window.report_at_return (ran : run (initial t) ps = some s)
    (w : Window f s u) (owned : BodyReturnPorts.singleBinder f.body = true)
    (decoded : D t g k = some (ports f)) :
    VariablePortReference.reports D t g k (ps ++ [w.cut]) (VariablePortReference.observe (ports f) u) := by
  refine ⟨ports f,u,decoded,?_,?_⟩
  · simp [FiniteSourceHistory.run_append,ran,run,w.step]
  · simp [observe?,List.all_eq_true.mpr (w.covers_at_return ran owned),guard]
end S8S10.PortOrigin.MultiOwnerBodyReturn
