import S8S10.GateInnerReference

namespace S8S10.PortOrigin.GateBaseCuts

open SourceReportSchedules (Selects)
open BindingChoice (binding)
open ReturnForkPartition (Common)
open GroupedResidualReports (raw interpretation)
open LampingSourceTableReader (markings)
open VariablePortReference (Ports Decoder)
open ProducerBindingTransport (Key)

private def apart [BEq α] (pos neg : Bool → List α) := [false,true].all fun i =>
  !(pos i).any (neg (!i)).contains

private theorem disjoint [BEq α] [LawfulBEq α] {pos neg : Bool → List α}
    (ok : apart pos neg = true) (diff : i ≠ j) : ¬ ∃ x, x ∈ pos i ∧ x ∈ neg j := by
  rintro ⟨x,left,right⟩
  have eq : j = !i := by cases i <;> cases j <;> simp_all
  subst j
  have one := List.all_eq_true.mp ok i (by cases i <;> simp)
  have both := List.any_eq_true.mpr ⟨x,left,List.contains_iff_mem.mpr right⟩
  simp [both] at one

def safeReturns (t : Term) (g : Net Tag) (k : Key) :=
  let safe := fun (D : Decoder) => (D t g k).all fun p => apart p.positive.get p.negative.get
  safe MultiOwnerBodyReturn.decode && safe IdentityCallerWindow.decode &&
    (MultiOwnerBodyReturn.fromKey t g k).all fun f => apart (AffineReturnPorts.sites f.row) (AffineReturnPorts.sites f.col)

theorem no_returns (ct : t.Closed) (ok : safeReturns t g k = true) :
    ¬ PositiveReportSupport.OffDiagonal BinderReturnReference.returns t g k := by
  rintro ⟨ps,w,ret,i,j,diff,occupied⟩
  simp only [safeReturns,Bool.and_eq_true] at ok
  have empty (D : Decoder) (yes : (D t g k).all (fun p => apart p.positive.get p.negative.get) = true)
      (rd : VariablePortReference.reports D t g k ps w) : False := by
    obtain ⟨p,s,dec,_,read⟩ := rd
    obtain ⟨ready,rfl⟩ := VariablePortReference.observed read
    simp only [dec,Option.all_some] at yes
    exact disjoint yes diff ((VariablePortReference.occupied ready).mp occupied)
  obtain (⟨_,direct⟩ | later) | affine := (BinderReturnReference.return_iff ct).mp ret
  · exact empty _ ok.1.1 direct
  · exact empty _ ok.1.2 later
  · obtain ⟨f,_,_,_,_,_,_,found,_⟩ := (show AffineReturnReference.reports _ _ _ _ _ from affine)
    have yes := ok.2
    simp only [found,Option.all_some] at yes
    exact disjoint yes diff ((AffineReturnReference.support found affine).mp occupied)

private theorem support (entry : binding (markings s rows) i j) : binding rows i j := by
  cases h : rows i j with
  | none => simp [binding,markings,h] at entry
  | some xs =>
    cases xs with
    | nil => simp [binding,markings,h] at entry
    | cons x xs => simp [binding,h]

/-- At an off-diagonal cell, return observations with disjoint arms are excluded. The remaining sources expose the ordinary common-cut use. -/
theorem shared (ct : t.Closed) (win : LampingBinderCut.window g k = some w)
    (cut : w.pins.commonCut t = some a) (ret : safeReturns t g k = true)
    (extra : GroupedResidualPins.decode g k = none)
    (rd : raw t g k ps rows) (diff : i ≠ j) (entry : binding rows i j) :
    Common (w.pins.pos.get i).uses (w.pins.neg.get j).uses := by
  rcases rd with ((old | copy) | local_) | later
  · change BinderReturnReference.reports t g k ps rows at old
    rcases old with old | returned
    case inr => exact (no_returns ct ret ⟨_,_,returned,i,j,diff,entry⟩).elim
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

theorem choice (ct : t.Closed) (win : LampingBinderCut.window g k = some w)
    (cut : (w.pins.commonCut t).isSome = true) (diag : GroupedConservativeWindows.diagonal w = true)
    (ret : safeReturns t g k = true) (extra : GroupedResidualPins.decode g k = none)
    (hit : InitialCutDecision.query t g k = some true) :
    Selects interpretation t g k d ↔ d = true := by
  obtain ⟨a,common⟩ := Option.isSome_iff_exists.mp cut
  obtain ⟨ps,rows,rd,pick⟩ := (InitialCutDecision.selects_iff ct).mpr hit
  have ann : Selects interpretation t g k true := by
    refine PositiveReportSupport.ann_iff.mpr ⟨⟨ps,rows,.inl (.inl (.inl (.inl (.inl (.inr rd))))),pick⟩,?_⟩
    rintro ⟨_,_,old,i,j,diff,entry⟩
    obtain ⟨origin,l,r⟩ := shared ct win common ret extra old diff entry
    have ij : j = !i := by cases i <;> cases j <;> simp_all
    subst j
    have one := List.all_eq_true.mp diag i (by cases i <;> simp)
    have both := List.any_eq_true.mpr ⟨origin,l,List.contains_iff_mem.mpr r⟩
    simp [both] at one
  exact ⟨fun h => PositiveReportSupport.consistent _ h ann,fun h => h ▸ ann⟩


def diagonal (t : Term) (g : Net Tag) (k : Key) :=
  ((LampingBinderCut.window g k).any fun w => (w.pins.commonCut t).isSome && GroupedConservativeWindows.diagonal w) &&
  safeReturns t g k && (GroupedResidualPins.decode g k).isNone &&
  (InitialCutDecision.query t g k == some true) && (GroupedLambdaSockets.fromKey g k).isNone

theorem ann (ct : t.Closed) (ok : diagonal t g k = true) : Selects SparseReferenceSchedules.meaning t g k true := by
  simp only [diagonal,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨win,ret⟩,extra⟩,query⟩,off⟩ := ok
  obtain ⟨w,atW,hit⟩ := (Option.any_eq_true ..).mp win
  obtain ⟨cut,diag⟩ := Bool.and_eq_true_iff.mp hit
  have early := (choice (d := true) ct atW cut diag ret extra query).mpr rfl
  have base := (BodyReportExtension.preserves ct ⟨_,early⟩).mpr early
  exact (SparseReferenceSchedules.old base
    (fun _ ⟨_,_,rd,_⟩ => SparseBindingEvidence.no_decode off rd) true).mpr rfl

def born (t : Term) (g : Net Tag) (k : Key) := BinderSubtreeReference.known t g k &&
  BinderAndSubtreeReports.check t g k [] [] && (BinderAndSubtreeReports.socket t g k == some false)

theorem comm (ct : t.Closed) (ok : born t g k = true) : Selects SparseReferenceSchedules.meaning t g k false := by
  simp only [born,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨known,exposed⟩,bit⟩ := ok
  have hit := (BinderAndSubtreeReports.choices ct).mpr
    (Or.inl ⟨⟨_,(BinderAndSubtreeReports.check_iff ct).mp exposed⟩,bit⟩)
  obtain ⟨ps,w,rd,pick⟩ := (BinderSubtreeReference.known_iff ct known).mpr hit
  have first : Selects GroupedResidualReports.interpretation t g k false :=
    PositiveReportSupport.comm_iff.mpr ⟨ps,w,.inl (.inl (.inl (.inl rd))),pick⟩
  have base := (BodyReportExtension.preserves ct ⟨_,first⟩).mpr first
  exact (SparseReferenceSchedules.old base (fun h => Bool.noConfusion h) false).mpr rfl

end S8S10.PortOrigin.GateBaseCuts

