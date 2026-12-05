import S8S10.RepeatedSecondAnnReport
import S8S10.RepeatedFirstCopyScope
namespace S8S10.PortOrigin.RepeatedSecondAnnCells
open RepeatedSource (source siteF siteX)
open RepeatedSecondAnnReport (graph key)
open RepeatedFirstCopyScope
open Development (Mark)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def binder (i : Bool) : Mark := Lineage.inserted ⟨siteF i,[]⟩ ⟨[.arg,.body,.fn],[]⟩
def leafMark (i : Bool) : Mark := Lineage.inserted ⟨siteF i,[]⟩ ⟨siteX false,[]⟩
def arms : NativeBinderSocketRead.Arms :=
  ⟨⟨[binder false],[binder true]⟩,⟨[leafMark false],[leafMark true]⟩,some [siteX false]⟩
theorem native_decoded : NativeBinderSocketRead.decode source graph key = some arms := rfl

theorem native_occupied : BindingChoice.binding (arms.cells owner) i j ↔ owner (leafMark j) = some (binder i) := by
  cases i <;> cases j <;>
    simp [BindingChoice.binding,NativeBinderSocketRead.Arms.cells,NativeBinderSocketRead.Arms.accepts,
      arms,Branches.get,leafMark,Lineage.inserted]

theorem native_no_cross :
    ¬ PositiveReportSupport.OffDiagonal NativeBinderSocketRead.computed source graph key := by
  rintro ⟨ps,rows,⟨ct,a,st,found,valid,observed⟩,i,j,off,occupied⟩
  cases Option.some.inj (native_decoded.symm.trans found)
  unfold NativeBinderSocketRead.observe at observed
  split at observed <;> try contradiction
  cases observed
  have bound := answer_sound ct valid (native_occupied.mp occupied)
  have pref := owner_prefix valid.ran bound
  cases i <;> cases j
  · exact off rfl
  · exact (by decide +kernel : ¬ MarkedScopeOrder.path (binder false) <+: MarkedScopeOrder.path (leafMark true)) pref
  · exact (by decide +kernel : ¬ MarkedScopeOrder.path (binder true) <+: MarkedScopeOrder.path (leafMark false)) pref
  · exact off rfl

def positivePin (i : Bool) : DynamicCopySockets.Pin :=
  ⟨⟨[.fn],[]⟩,⟨siteF i,[]⟩,⟨siteX false,[]⟩,[]⟩
def negativePin (j : Bool) : DynamicCopySockets.Pin :=
  ⟨⟨[.fn],[]⟩,⟨siteF j,[]⟩,⟨[.arg,.body,.fn,.body],[]⟩,[.fn]⟩
theorem positive_pin (i : Bool) : DynamicCopySockets.pin graph key.1 i = some (positivePin i) := by cases i <;> rfl
theorem negative_pin (j : Bool) : DynamicCopySockets.pin graph key.2 j = some (negativePin j) := by cases j <;> rfl

/-- A copied report's roots really resolve in a reachable post-beta source.
Their shared descendant forces equality of the original f-use coordinate. -/
theorem copied_no_cross :
    ¬ PositiveReportSupport.OffDiagonal CopiedProducerReports.reports source graph key := by
  rintro ⟨ps,rows,⟨pre,s,cut,u,ran,event,_,_,covered,rfl⟩,i,j,off,occupied⟩
  obtain ⟨ws,cell,nonempty⟩ := markings_nonempty occupied
  obtain ⟨l,left,rest⟩ := Option.bind_eq_some_iff.mp cell
  obtain ⟨r,right,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  obtain ⟨⟨v,b⟩,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨a,_,rest⟩ := List.mem_filterMap.mp mem
  obtain ⟨z,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,guarded,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  have below : l.isPrefixOf v = true ∧ r.isPrefixOf v = true := by
    simpa [guard,Bool.and_eq_true] using guarded
  have left' : (positivePin i).resolve s u cut = some l := by
    simpa only [DynamicCopySockets.root,positive_pin,Option.bind_some] using left
  have right' : (negativePin j).resolve s u cut = some r := by
    simpa only [DynamicCopySockets.root,negative_pin,Option.bind_some] using right
  obtain ⟨lm,hl⟩ := resolve_mark _ left'
  obtain ⟨rm,hr⟩ := resolve_mark _ right'
  have after_ : FiniteSourceHistory.run (FiniteSourceHistory.initial source) (pre ++ [cut]) = some u := by
    simp [FiniteSourceHistory.run_append,ran,FiniteSourceHistory.run,event_step event]
  have same := first_of_common after_ hl hr (List.isPrefixOf_iff_prefix.mp below.1)
    (List.isPrefixOf_iff_prefix.mp below.2) (show (Lineage.inserted (positivePin i).use lm).copies = siteF i :: lm.copies from rfl)
    (show (Lineage.inserted (negativePin j).use rm).copies = siteF j :: rm.copies from rfl)
  cases i <;> cases j <;> first | exact off rfl | contradiction
end S8S10.PortOrigin.RepeatedSecondAnnCells
