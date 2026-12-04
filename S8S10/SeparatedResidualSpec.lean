import S8S10.GroupedResidualSeparation
import S8S10.GroupedResidualSpec

namespace S8S10.PortOrigin.SeparatedResidualSpec

open SourceReportSchedules (Selects)
open GroupedResidualReports (interpretation raw reports)
open GroupedResidualSource (lambdaBody cells)
open GroupedResidualPins (Pins)
open Development (Mark Marked)
open BindingChoice (binding select)
open MarkedScopeOrder (path)
open FiniteSourceHistory (run initial)
open VariablePortReference (owner)

/-- A property of the decoded source marks, testable before consulting any
    source script. One variable cannot have incomparable lambda ancestors. -/
def Apart (p : Pins) : Prop := ∀ i j, i ≠ j →
  ¬ (path (p.positive.get i) <+: path (p.negative.get j) ∨
     path (p.negative.get j) <+: path (p.positive.get i))

/-- Both endpoint lambdas must be present. The negative body contains an
    actual variable bound to the indicated positive lambda. -/
def WireAt (s : Marked) (p : Pins) (i j : Bool) : Prop := ∃ a body c shell v,
  lambdaBody s (p.positive.get i) = some (a,body) ∧ lambdaBody s (p.negative.get j) = some (c,shell) ∧
  VariableCopyBirth.Var shell v ∧ owner s v = some (p.positive.get i)

private theorem total_of {p : Pins} (pos : lambdaBody s (p.positive.get i) = some a)
    (neg : lambdaBody s (p.negative.get j) = some b) :
    ∃ ws, cells s p.positive.get p.negative.get i j = some ws := by simp [cells,pos,neg]

theorem wire_iff : binding (cells s p.positive.get p.negative.get) i j ↔ WireAt s p i j := by
  constructor
  · intro yes
    obtain ⟨ws,hit,nonempty⟩ := (Option.any_eq_true ..).mp yes
    obtain ⟨⟨v,b⟩,mem⟩ := List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using nonempty)
    obtain ⟨rfl,edge,c,shell,neg,inside⟩ := GroupedResidualSource.member hit |>.mp mem
    cases pos : lambdaBody s (p.positive.get i) with
    | none => simp [cells,pos] at hit
    | some pair => exact ⟨pair.1,pair.2,c,shell,v,pos,neg,inside,edge⟩
  · rintro ⟨a,body,c,shell,v,pos,neg,inside,edge⟩
    obtain ⟨ws,hit⟩ := total_of pos neg
    have mem : (v,p.positive.get i) ∈ ws := (GroupedResidualSource.member hit).mpr ⟨rfl,edge,c,shell,neg,inside⟩
    exact (Option.any_eq_true ..).mpr ⟨ws,hit,by simpa using List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_,mem⟩⟩

/-- One finite source history must witness both bindings together. No
    normalization, exhaustive search, or physical decision is an input. -/
def Exposed (t : Term) (p : Pins) : Prop := ∃ ps s, run (initial t) ps = some s ∧ ∀ j, WireAt s p j j

theorem no_off (ct : t.Closed) (found : GroupedResidualPins.decode g k = some p) (apart : Apart p) :
    ¬ PositiveReportSupport.OffDiagonal raw t g k := by
  rintro ⟨ps,w,(old|⟨q,s,name,ran,rfl,_⟩),i,j,ne,yes⟩
  · exact GroupedResidualSeparation.no_old ct found old
  · cases Option.some.inj (found.symm.trans name)
    exact apart i j ne (GroupedResidualSource.comparable ran yes)

/-- Exact characterization for this whole class of reachable source marks.
    The producer decoder and the two positive source edges imply the
    allowed patch; a missing joint witness leaves the site uncovered. -/
theorem selects_iff (ct : t.Closed) (found : GroupedResidualPins.decode g k = some p) (apart : Apart p) :
    Selects interpretation t g k d ↔ d = true ∧ Exposed t p := by
  have off := no_off ct found apart
  constructor
  · intro yes
    cases d with
    | false => exact (off (PositiveReportSupport.comm_off (PositiveReportSupport.comm_iff.mp yes))).elim
    | true =>
      obtain ⟨ps,w,rd,pick⟩ := PositiveReportSupport.forget yes
      rcases rd with old | ⟨q,s,name,ran,rfl,_⟩
      · exact (GroupedResidualSeparation.no_old ct found old).elim
      · cases Option.some.inj (found.symm.trans name)
        refine ⟨rfl,ps,s,ran,fun j => wire_iff.mp ?_⟩
        exact ((((BindingChoice.select_eq_some_iff _ true).mp pick).2 true).mpr rfl j j).mp (by simp [Patch.supports_ann])
  · rintro ⟨rfl,ps,s,ran,both⟩
    apply PositiveReportSupport.ann_iff.mpr
    let w := cells s p.positive.get p.negative.get
    have total (i j : Bool) : (w i j).isSome = true := by
      obtain ⟨_,_,_,_,_,l,_,_⟩ := both i
      obtain ⟨_,_,_,_,_,_,r,_⟩ := both j
      exact Option.isSome_iff_exists.mpr (total_of l r)
    have record : raw t g k ps w := Or.inr ⟨p,s,found,ran,rfl,total⟩
    refine ⟨⟨ps,w,record,BindingChoice.select_by_occupancy true total (fun i j => ?_)⟩,off⟩
    rw [Patch.supports_ann,beq_iff_eq]
    exact ⟨fun h => Classical.byContradiction (fun ne => off ⟨ps,w,record,i,j,ne,h⟩),
      fun eq => by subst j; exact wire_iff.mpr (both i)⟩

/-- The two residuals satisfy the general criterion using one legal
    source history. The result does not use their previously selected bits. -/
theorem grouped (side : Bool) : Selects interpretation GroupedSelfLive.src GroupedSelfConsequences.seed.net
    (GroupedSelfBlocked.pair side) d ↔ d = true := by
  let pins := GroupedResidualPins.examplePins side
  have disjoint : Apart pins := by
    intro i j ne
    simp only [pins,GroupedResidualReports.row_marks,GroupedResidualReports.col_marks]
    cases i <;> cases j <;> first | contradiction | cases side <;> decide +kernel
  rw [selects_iff GroupedSelfLive.closed (GroupedResidualPins.at_pair side) disjoint]
  apply and_iff_left_of_imp
  intro _
  refine ⟨_,_,GroupedResidualSource.ran,fun j => wire_iff.mp ?_⟩
  simp [GroupedResidualReports.row_marks,GroupedResidualReports.col_marks,binding,GroupedResidualSource.full]

end S8S10.PortOrigin.SeparatedResidualSpec
