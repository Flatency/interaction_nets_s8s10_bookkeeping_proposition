import S8S10.GroupedConservativeAudit

namespace S8S10.PortOrigin.GroupedConservativeWindows

open SourceReportSchedules (Selects)
open BindingChoice (binding)
open ReturnForkPartition (Common)
open GroupedResidualReports (raw interpretation)
open LampingSourceTableReader (markings)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

private theorem support (entry : binding (markings s rows) i j) : binding rows i j := by
  cases h : rows i j with
  | none => simp [binding,markings,h] at entry
  | some xs =>
    cases xs with
    | nil => simp [binding,markings,h] at entry
    | cons x xs => simp [binding,h]

/-- Every occupied old or copied cell at a common cut has an original
    use in the intersection of the two corresponding input fork arms. -/
theorem shared (ct : t.Closed) (win : LampingBinderCut.window g k = some w)
    (cut : w.pins.commonCut t = some a) (ret : MultiOwnerBodyReturn.fromKey t g k = none)
    (extra : GroupedResidualPins.decode g k = none)
    (rd : raw t g k ps rows) (entry : binding rows i j) :
    Common (w.pins.pos.get i).uses (w.pins.neg.get j).uses := by
  rcases rd with ((old | copy) | local_) | later
  · change BinderReturnReference.reports t g k ps rows at old
    rw [BinderReturnReference.no_return ct (by simp [MultiOwnerBodyReturn.decode,ret])
      (by simp [IdentityCallerWindow.decode,IdentityCallerWindow.ticket,ret])] at old
    rcases old with ((direct | birth) | tree) | grouped
    · obtain ⟨arms,s,dec,ran,observed⟩ := (NativeBinderSocketRead.reports_iff ct).mp direct
      unfold NativeBinderSocketRead.observe at observed
      split at observed <;> try contradiction
      cases observed
      exact OldNativeCutAgreement.native_cell win dec ran entry
    · obtain ⟨_,_,_,_,_,dec,_⟩ := birth
      rw [OldNativeCutAgreement.no_birth win] at dec
      contradiction
    · obtain ⟨e,read,_,rfl⟩ := (InputGraphSocketBindings.reports_iff ct).mp tree
      unfold InputGraphSocketBindings.exposure at read
      obtain ⟨_,found,tail⟩ := Option.bind_eq_some_iff.mp read
      cases Option.some.inj (win.symm.trans found)
      obtain ⟨c,common,h⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨u,fire,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ResidualInitialCut.rows_common _ common fire (support entry)
    · obtain ⟨_,_,_,found,_,seen,rfl⟩ := (GroupedSocketLamping.reports_iff ct).mp grouped
      obtain ⟨_,_,_,_,_,ran,loc,read⟩ := seen i
      obtain ⟨_,wire⟩ := (FirstForkCertificate.cell_iff loc read).mp entry
      exact OldGroupedCutAgreement.grouped_wire win cut found ran wire
  · obtain ⟨p,q,hp,hq,eq⟩ := CopiedPinSeparation.occupied copy entry
    have pos := CopiedInitialCutAgreement.pin_group hp (CopiedInitialCutAgreement.window_groups win i).1
    have neg := CopiedInitialCutAgreement.pin_group hq (CopiedInitialCutAgreement.window_groups win j).2
    exact ⟨p.use.origin,by simp [pos],by simp [neg,eq]⟩
  · obtain ⟨_,_,s,e,_,_,_,hit,_,rfl⟩ := local_
    obtain ⟨⟨old,was,motion⟩,common,_,fresh⟩ := ResidualInitialCut.read_spec hit
    cases Option.some.inj (win.symm.trans was)
    exact ResidualInitialCut.common_before motion (ResidualInitialCut.rows_common e.window common fresh (support entry))
  · obtain ⟨_,_,found,_⟩ := later
    simp [extra] at found

def diagonal (w : LampingBinderCut.Window) := [false,true].all fun i =>
  !(w.pins.pos.get i).uses.any (w.pins.neg.get (!i)).uses.contains

theorem choice (ct : t.Closed) (win : LampingBinderCut.window g k = some w)
    (cut : (w.pins.commonCut t).isSome = true) (diag : diagonal w = true)
    (ret : MultiOwnerBodyReturn.fromKey t g k = none) (extra : GroupedResidualPins.decode g k = none)
    (hit : InitialCutDecision.query t g k = some true) :
    Selects interpretation t g k d ↔ d = true := by
  obtain ⟨a,common⟩ := Option.isSome_iff_exists.mp cut
  obtain ⟨ps,rows,rd,pick⟩ := (InitialCutDecision.selects_iff ct).mpr hit
  have ann : Selects interpretation t g k true := by
    refine PositiveReportSupport.ann_iff.mpr ⟨⟨ps,rows,.inl (.inl (.inl (.inl (.inl (.inr rd))))),pick⟩,?_⟩
    rintro ⟨_,_,old,i,j,diff,entry⟩
    obtain ⟨origin,l,r⟩ := shared ct win common ret extra old entry
    have ij : j = !i := by cases i <;> cases j <;> simp_all
    subst j
    have one := List.all_eq_true.mp diag i (by cases i <;> simp)
    have both := List.any_eq_true.mpr ⟨origin,l,List.contains_iff_mem.mpr r⟩
    simp [both] at one
  exact ⟨fun h => PositiveReportSupport.consistent _ h ann,fun h => h ▸ ann⟩

end S8S10.PortOrigin.GroupedConservativeWindows
