import S8S10.PositiveReportSupport
import S8S10.MandatoryCopyGap
import S8S10.LocalCutHistory

namespace S8S10.PortOrigin.InitialPositiveEnvelope

open MandatoryCopyGap (source g seed endpoint frames atStep closed)
open SourceReportSchedules (Selects reader)
open PositiveReportSupport (confirmed OffDiagonal)
open BindingChoice (binding)
open ProducerBindingTransport (key)
open ReturnForkPartition (Common)
open LampingSourceTableReader (markings)

def first := (key (atStep 3) 16 17).get (by decide +kernel)
def window := (LampingBinderCut.window g first).get (by decide +kernel)

theorem named : key (atStep 3) 16 17 = some first := (Option.some_get _).symm

private theorem win : LampingBinderCut.window g first = some window := (Option.some_get _).symm
private theorem cut : window.pins.commonCut source = some [.fn] := by decide +kernel

private theorem same_arm (i j : Bool) (shared : Common (window.pins.pos.get i).uses (window.pins.neg.get j).uses) :
    i = j := by
  obtain ⟨a,ha,hb⟩ := shared
  have yes := List.any_eq_true.mpr ⟨a,ha,List.contains_iff_mem.mpr hb⟩
  have law : ∀ i j : Bool, (window.pins.pos.get i).uses.any (window.pins.neg.get j).uses.contains = (i == j) :=
    by decide +kernel
  exact beq_iff_eq.mp ((law i j).symm.trans yes)

private theorem marks_support (entry : binding (markings s rows) i j) : binding rows i j := by
  cases h : rows i j with
  | none => simp [binding,markings,h] at entry
  | some xs =>
    cases xs with
    | nil => simp [binding,markings,h] at entry
    | cons x xs => simp [binding,h]

private theorem from_initial (rd : InputGraphSocketBindings.computed source g first ps rows)
    (entry : binding rows i j) : i = j := by
  obtain ⟨e,read,_,rfl⟩ := (InputGraphSocketBindings.reports_iff closed).mp rd
  unfold InputGraphSocketBindings.exposure at read
  obtain ⟨old,found,h⟩ := Option.bind_eq_some_iff.mp read
  cases Option.some.inj (win.symm.trans found)
  obtain ⟨c,common,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,fire,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact same_arm i j (ResidualInitialCut.rows_common window common fire (marks_support entry))

private theorem from_grouped (rd : BinderSubtreeReference.graphRows source g first ps rows)
    (entry : binding rows i j) : i = j := by
  obtain ⟨sockets,ans,_,found,_,seen,rfl⟩ := (GroupedSocketLamping.reports_iff closed).mp rd
  obtain ⟨_,_,s,rs,_,ran,loc,read⟩ := seen i
  obtain ⟨_,wire⟩ := (FirstForkCertificate.cell_iff loc read).mp entry
  exact same_arm i j (OldGroupedCutAgreement.grouped_wire win cut found ran wire)

private theorem from_residual (rd : LocalCutHistory.reports source g first ps rows)
    (entry : binding rows i j) : i = j := by
  obtain ⟨_,_,s,e,_,_,_,hit,_,rfl⟩ := rd
  obtain ⟨⟨old,w,motion⟩,common,_,fresh⟩ := ResidualInitialCut.read_spec hit
  cases Option.some.inj (win.symm.trans w)
  exact same_arm i j (ResidualInitialCut.common_before motion
    (ResidualInitialCut.rows_common e.window common fresh (marks_support entry)))

/-- No report at the first waiting pair, on any script, can have a
    nonempty off-diagonal cell. No terminal or fuel bound enters the proof. -/
theorem diagonal (rd : LocalCutHistory.combined source g first ps rows) (entry : binding rows i j) : i = j := by
  rcases rd with (old | copy) | local_
  · have ret : MultiOwnerBodyReturn.fromKey source g first = none := Option.isNone_iff_eq_none.mp (by decide +kernel)
    change BinderReturnReference.reports source g first ps rows at old
    rw [BinderReturnReference.no_return (g := g) (k := first) closed (by simp [MultiOwnerBodyReturn.decode,ret])
      (by simp [IdentityCallerWindow.decode,IdentityCallerWindow.ticket,ret])] at old
    rcases old with (native | tree) | grouped
    · have none_ : NativeBinderSocketRead.decode source g first = none := Option.isNone_iff_eq_none.mp (by decide +kernel)
      exact (BinderSubtreeReference.absent none_ native).elim
    · exact from_initial tree entry
    · exact from_grouped grouped entry
  · have present := (CopiedPinSeparation.pins_defined copy false false).1
    have no : (DynamicCopySockets.pin g first.1 false).isSome = false := by decide +kernel
    rw [no] at present
    contradiction
  · exact from_residual local_ entry

theorem no_off : ¬ OffDiagonal LocalCutHistory.combined source g first := by
  rintro ⟨_,_,rd,i,j,ne,entry⟩
  exact ne (diagonal rd entry)

theorem first_ann : Selects (confirmed LocalCutHistory.combined) source g first true := by
  refine PositiveReportSupport.ann_iff.mpr ⟨?_,no_off⟩
  have yes : InitialCutDecision.query source g first = some true := by decide +kernel
  obtain ⟨xs,rows,rd,pick⟩ := (InitialCutDecision.selects_iff closed).mpr yes
  exact ⟨xs,rows,.inl (.inl (.inl (.inl (.inr rd)))),pick⟩

theorem first_choice : Selects (confirmed LocalCutHistory.combined) source g first b ↔ b = true :=
  ⟨fun picked => PositiveReportSupport.consistent _ picked first_ann,fun eq => eq ▸ first_ann⟩

theorem at_first : SourceTableSemantics.Justifies (reader (confirmed LocalCutHistory.combined))
    source (atStep 3) 16 17 b ↔ b = true := by
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps (MandatoryCopyGap.raw 3).steps]
  exact first_choice

/-- The actual eleven native frames remain legal under the candidate.
    Their sole fan decision occurs at the first, independently checked key. -/
theorem legal : Schedule.Trace (SourceTableSemantics.Fires (reader (confirmed LocalCutHistory.combined)) source)
    frames seed endpoint := by
  apply SourceTableSemantics.realize (MandatoryCopyGap.raw 11)
  let ok := fun (c : SourceHistoryJoin.Contact) => (key c.state c.positive c.negative == some first) && c.answer
  have all_ : (TraceSourceJoin.contacts [] frames).all ok = true := by decide +kernel
  intro c mem
  obtain ⟨id,bit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_ c mem)
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil (MandatoryCopyGap.raw 11) c mem
  rw [SharedInputGraphSpec.named _ (beq_iff_eq.mp id),RefState.initialNet_of_steps pre]
  exact first_choice.mpr bit

end S8S10.PortOrigin.InitialPositiveEnvelope
