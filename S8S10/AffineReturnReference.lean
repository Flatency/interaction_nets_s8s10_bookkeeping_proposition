import S8S10.AffineReturnPorts

namespace S8S10.PortOrigin.AffineReturnReference

open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (initial run)
open AffineOccurrenceTransport (affine)
open AffineReturnPorts (sites sourceLeaves allUses wireVar ports Window name)
open VariablePortReference (observe? owner)
open BodyReturnDomain (Focus)
open SourceReportSchedules (Reports reader)
open LampingCheckpointWires (inputWire after)

theorem populated (b : Term) : ∃ p, p ∈ BodyReturnPorts.leaves b := by
  induction b with
  | var => exact ⟨[],.head _⟩
  | lam _ ih => obtain ⟨p,h⟩ := ih; exact ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩⟩
  | app f x ih _ => obtain ⟨p,h⟩ := ih; exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩)⟩

theorem on_arms (mem : x ∈ (ports f s).all) : ∃ a ∈ allUses f, ∃ l ∈ sourceLeaves f, wireVar s a l = x := by
  simp only [ports,VariablePortReference.Ports.all,List.mem_append,AffineReturnPorts.arm,List.mem_flatMap,List.mem_map] at mem
  rcases mem with ((h | h) | h) | h <;> obtain ⟨a,ha,l,hl,eq⟩ := h <;>
    exact ⟨a,by simp [allUses,ha],l,hl,eq⟩

theorem checked (ct : t.Closed) (ran : run (initial t) xs = some s) (ok : affine t xs = true)
    (w : Window f s u) :
    observe? (ports f s) u = some (VariablePortReference.observe (ports f s) u) := by
  have all_ (x) (h : x ∈ (ports f s).all) : (owner u x).isSome := by
    obtain ⟨a,ha,l,hl,rfl⟩ := on_arms h
    exact (w.wire ct ran ok ha hl).2
  simp [observe?,List.all_eq_true.mpr all_,guard]

/-- The affine prefix locates source occurrences for the decoded native
    producers; the final beta supplies the actual copy. Additional source
    steps may be observed when every arm still has a reading. -/
def reports : Reports := fun t g k xs rows => ∃ f pre s c u rest z,
  MultiOwnerBodyReturn.fromKey t g k = some f ∧ affine t pre = true ∧ run (initial t) pre = some s ∧
  AffineReturnPorts.expose f s = some (c,u) ∧ xs = pre ++ c :: rest ∧ run u rest = some z ∧
  observe? (ports f s) z = some rows

theorem at_copy (ct : t.Closed) (key : MultiOwnerBodyReturn.fromKey t g k = some f)
    (ran : run (initial t) pre = some s) (ok : affine t pre = true)
    (exposed : AffineReturnPorts.expose f s = some (c,u)) :
    reports t g k (pre ++ [c]) (VariablePortReference.observe (ports f s) u) := by
  obtain ⟨w,rfl⟩ := AffineReturnPorts.exposed exposed
  exact ⟨f,pre,s,_,u,[],u,key,ok,ran,exposed,rfl,rfl,checked ct ran ok w⟩

/-- The original row and column operands are known from the native
    producers before selecting a source witness. No agreement about the
    witness's sequence, dynamic marks, or patch is a premise. -/
theorem support (key : MultiOwnerBodyReturn.fromKey t g k = some f) (hit : reports t g k xs rows) :
    BindingChoice.binding rows i j ↔ ∃ a ∈ sites f.row i, a ∈ sites f.col j := by
  obtain ⟨z,pre,s,c,u,rest,v,atZ,_,_,_,_,_,seen⟩ := hit
  cases Option.some.inj (atZ.symm.trans key)
  obtain ⟨cov,rfl⟩ := VariablePortReference.observed seen
  rw [VariablePortReference.occupied cov]
  constructor
  · rintro ⟨x,inside⟩
    obtain ⟨a,hi,hj,_,_,_⟩ := AffineReturnPorts.cell_contains.mp inside
    exact ⟨a,hi,hj⟩
  · rintro ⟨a,i_,j_⟩
    obtain ⟨p,hp⟩ := populated f.body
    exact ⟨_,AffineReturnPorts.cell_contains.mpr ⟨a,i_,j_,_,List.mem_map.mpr ⟨_,hp,rfl⟩,rfl⟩⟩

theorem consistent : SourceReportSchedules.Consistent reports := by
  rintro t g k a b ⟨xs,q,one,sel⟩ ⟨ys,r,two,sel'⟩
  have keep := one
  obtain ⟨f,_,_,_,_,_,_,key,_⟩ := keep
  have same : BindingChoice.binding q = BindingChoice.binding r := funext fun i => funext fun j =>
    propext ((support key one).trans (support key two).symm)
  exact ((BindingChoice.select_eq_some_iff ..).mp sel').2 a |>.mp
    (same ▸ (((BindingChoice.select_eq_some_iff ..).mp sel).2 a).mpr rfl)

/-- All wires of a successful report, including negative membership, can
    also be checked using the input Lamping graph and the ordinary suffix. -/
theorem graph (ct : t.Closed) (hit : reports t g k xs rows) :
    ∃ f pre s, MultiOwnerBodyReturn.fromKey t g k = some f ∧ affine t pre = true ∧ run (initial t) pre = some s ∧
    ∀ i j x b, (∃ ws, rows i j = some ws ∧ (x,b) ∈ ws) ↔
      (∃ a ∈ sites f.row i, a ∈ sites f.col j ∧ ∃ l ∈ sourceLeaves f, wireVar s a l = x) ∧
      after (inputWire t) (initial t) xs x b := by
  obtain ⟨f,pre,s,c,u,rest,v,key,ok,ran,show_,rfl,tail,seen⟩ := hit
  obtain ⟨w,rfl⟩ := AffineReturnPorts.exposed show_
  obtain ⟨_,rfl⟩ := VariablePortReference.observed seen
  have full_ : run (initial t) (pre ++ w.cut :: rest) = some v := by
    simp [FiniteSourceHistory.run_append,ran,run,w.fire,tail]
  refine ⟨f,pre,s,key,ok,ran,fun i j x b => ?_⟩
  have e := LampingCheckpointWires.input_cell (x := x) (b := b) (i := i) (j := j) ct full_ (ports f s)
  simpa only [VariablePortReference.observe,Option.some.injEq,exists_eq_left',AffineReturnPorts.cell_contains] using e

end S8S10.PortOrigin.AffineReturnReference
