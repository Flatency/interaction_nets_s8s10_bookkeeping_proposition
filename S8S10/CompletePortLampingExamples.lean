import S8S10.CompletePortLamping
import S8S10.CompleteRepeatedCalls
import S8S10.OpenLampingFamily

namespace S8S10.PortOrigin.CompletePortLampingExamples

open Source (Addr)
open LampingProjection (encode FamilyAccess AccessBinds)
open CompletePortLamping (Ports table entries occupied)
open BindingChoice (binding select)
open RepeatedLampingFamily (pinAddress)
open Schedule (Steps)

/-- Each auxiliary determines its own endpoint of the proposed lexical wire.
    The two native states may have independent allocation histories. -/
def repeatPorts (row : RefState) (p : Nat) (col : RefState) (n : Nat) : Ports :=
  ⟨fun i => (pinAddress row p i).map fun owner _ a => a == owner,
   fun j => (pinAddress col n j).map fun use v _ => v == use⟩

private theorem lookup_pins (pre : Steps (RefStep o) len RepeatedTrace.initial r)
    (pair : CompleteRepeatedCalls.Named r p n c) (i : Bool) :
    pinAddress r p i = some (RepeatedLocalHistory.underLambda c ++ RepeatedLocalHistory.binder i) ∧
    pinAddress r n i = some (RepeatedLocalHistory.underLambda c ++ RepeatedLocalHistory.occurrence i) := by
  simp only [pinAddress,(CompleteRepeatedCalls.ports pre pair i).1,(CompleteRepeatedCalls.ports pre pair i).2]
  cases c <;> cases i <;> decide

noncomputable abbrev repeatTable (g : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode RepeatedSource.source)))
    (r : RefState) (p : Nat) (s : RefState) (n : Nat) :=
  table RepeatedLampingFamily.developed (AccessBinds g.net (.inl ())) (repeatPorts r p s n)

private theorem present_empty {cell : Option (List α)} (known : cell.isSome = true)
    (empty : ¬ cell.any (fun xs => !xs.isEmpty) = true) : cell = some [] := by
  cases cell with
  | none => contradiction
  | some xs => cases xs <;> simp_all

/-- On the graph produced by one actual family step, the table is diagonal
    for the same dynamic call. Taking the positive arm from one call and
    the negative arm from the other produces four observed empty cells. -/
theorem repeated :
    ∃ before after_, FamilyAccess (encode RepeatedSource.source) (encode RepeatedSource.afterOuter.erase)
      (encode RepeatedLampingFamily.developed.erase) [RepeatedLampingFamily.cut false,RepeatedLampingFamily.cut true]
      before after_ ∧ ∀ {o len r p n c q steps s a b d},
      Steps (RefStep o) len RepeatedTrace.initial r → CompleteRepeatedCalls.Named r p n c →
      Steps (RefStep q) steps RepeatedTrace.initial s → CompleteRepeatedCalls.Named s a b d →
      let cells := repeatTable after_ r p s b
      (∀ i j, binding cells i j ↔ c = d ∧ i = j) ∧
      (c = d → select cells = some true) ∧
      (c ≠ d → (∀ i j, cells i j = some []) ∧ select cells = none) := by
  obtain ⟨before,after_,stage,law⟩ := CompleteRepeatedCalls.lamping
  refine ⟨before,after_,stage,?_⟩
  intro o len r p n c q steps s a b d left pos right neg
  let cells := repeatTable after_ r p s b
  have full (i j : Bool) : (cells i j).isSome = true := by
    simp [cells,repeatTable,table,repeatPorts,(lookup_pins left pos i).1,(lookup_pins right neg j).2]
  have support (i j : Bool) : binding cells i j ↔ c = d ∧ i = j := by
    have hp := (lookup_pins left pos i).1
    have hn := (lookup_pins right neg j).2
    have arms := occupied (s := RepeatedLampingFamily.developed) (p := repeatPorts r p s b)
      (i := i) (j := j) (left := fun _ a => a == RepeatedLocalHistory.underLambda c ++ RepeatedLocalHistory.binder i)
      (right := fun v _ => v == RepeatedLocalHistory.underLambda d ++ RepeatedLocalHistory.occurrence j) stage.after_matches
      (by simp only [repeatPorts,hp,Option.map_some]) (by simp only [repeatPorts,hn,Option.map_some])
    change binding (repeatTable after_ r p s b) i j ↔ _
    rw [← law left pos right neg i j]
    simpa [repeatTable,RepeatedLampingFamily.PinBinds,hp,hn] using arms
  refine ⟨support,fun same => BindingChoice.select_by_occupancy true full (fun i j => ?_),fun diff => ?_⟩
  · simpa [same,Patch.supports_ann] using support i j
  · have empty (i j) := present_empty (full i j) (fun h => diff ((support i j).mp h).1)
    have grid : cells = (fun _ _ => some []) := funext fun i => funext (empty i)
    exact ⟨empty,by change select cells = none; rw [grid]; decide⟩

/-- Obtain the four candidate sets from the actual native observation. -/
def openPorts (obs : Observation) : Ports :=
  ⟨fun i => some (fun _ a => (obs.binders.get i).contains (internalAddress a)),
   fun j => some (fun v _ => (obs.variables.get j).contains (internalAddress v))⟩

def openImage := (FiniteSourceHistory.run OpenLocalHistory.initial OpenLocalHistory.outerFirst).get (by decide)

theorem open_checkpoint : FiniteSourceHistory.run OpenLocalHistory.initial OpenLocalHistory.outerFirst = some openImage ∧
    openImage.erase = Source.developed := ⟨(Option.some_get _).symm,by decide⟩

noncomputable abbrev openTable (g : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode Source.openSource)))
    (obs : Observation) := table openImage (AccessBinds g.net (.inl ())) (openPorts obs)

/-- All marked pairs in each cell come from the indicated occurrence and
    its own enclosing copy of Y. Each of the four cells contains a binding. -/
theorem open_first :
    ∃ before after_, FamilyAccess (encode Source.openSource) (encode OpenLampingFamily.afterOuter.erase)
      (encode Source.developed) [OpenLampingFamily.copies false,OpenLampingFamily.copies true] before after_ ∧
      ∀ {o len r p n}, Steps (RefStep o) len Trace.openStart r → Trace.NoEarlierFan r → HistoryOracle.LiveFan r p n →
      ∃ obs, openCut r p n = some obs ∧
        (∀ i j, ∃ ws, openTable after_ obs i j = some ws ∧ ∀ x y, (x,y) ∈ ws ↔
          RepeatedSource.markAt openImage (Source.openOccurrence i j) = some x ∧
          RepeatedSource.markAt openImage (Source.copyY i) = some y) ∧
        select (openTable after_ obs) = some false := by
  obtain ⟨before,after_,stage⟩ := OpenLampingFamily.shared_stage
  refine ⟨before,after_,stage,?_⟩
  intro o len r p n pre first live
  have current := (OpenLampingFamily.exact_wire (i := false) (j := false) stage.after_matches pre first live).mpr rfl
  obtain ⟨obs,found,_,_,_⟩ := current
  refine ⟨obs,found,?_,?_⟩
  · intro i j
    refine ⟨_,rfl,?_⟩
    intro x y
    rw [CompletePortLamping.mem_entries]
    constructor
    · rintro ⟨v,a,mv,ma,owner,use,edge⟩
      have exact_ := (OpenLampingFamily.exact_wire stage.after_matches pre first live).mp
        (show OpenLampingFamily.PortWire after_ r p n i j v a from
          ⟨obs,found,List.contains_iff_mem.mp use,List.contains_iff_mem.mp owner,edge⟩)
      cases Prod.mk.inj exact_ with
      | intro hv ha => exact ⟨hv ▸ mv,ha ▸ ma⟩
    · rintro ⟨xmark,ymark⟩
      obtain ⟨seen,read,use,owner,edge⟩ := (OpenLampingFamily.exact_wire (i := i) (j := j)
        stage.after_matches pre first live).mpr rfl
      cases Option.some.inj (read.symm.trans found)
      exact ⟨_,_,xmark,ymark,List.contains_iff_mem.mpr owner,List.contains_iff_mem.mpr use,edge⟩
  · apply BindingChoice.select_by_occupancy false (fun _ _ => rfl)
    intro i j
    rw [Patch.supports_comm]
    refine ⟨fun _ => rfl,fun _ => ?_⟩
    have matched := stage.after_matches
    rw [← open_checkpoint.2] at matched
    apply (occupied (s := openImage) (p := openPorts obs) matched rfl rfl).mpr
    obtain ⟨seen,read,use,owner,edge⟩ := (OpenLampingFamily.exact_wire (i := i) (j := j)
      stage.after_matches pre first live).mpr rfl
    cases Option.some.inj (read.symm.trans found)
    exact ⟨_,_,List.contains_iff_mem.mpr owner,List.contains_iff_mem.mpr use,edge⟩

/-- The five-step and reordered native prefixes expose the same four candidate
    sets at different allocations. Both read the same actual family graph. -/
theorem open_realized :
    ∃ before after_, FamilyAccess (encode Source.openSource) (encode OpenLampingFamily.afterOuter.erase)
      (encode Source.developed) [OpenLampingFamily.copies false,OpenLampingFamily.copies true] before after_ ∧
      ∃ obs, openCut Trace.openMeet 18 23 = some obs ∧ openCut Trace.openAltMeet 22 17 = some obs ∧
        select (openTable after_ obs) = some false := by
  obtain ⟨before,after_,stage,inspect⟩ := open_first
  obtain ⟨obs,found,_,choice⟩ := inspect (Trace.open_reachable (fun _ _ _ => false)) Trace.open_no_earlier Trace.open_active
  exact ⟨before,after_,stage,obs,found,open_three_schedules.1.trans found,choice⟩

end S8S10.PortOrigin.CompletePortLampingExamples
