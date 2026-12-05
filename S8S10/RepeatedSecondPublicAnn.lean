import S8S10.RepeatedSecondAnnCells
import S8S10.SingleUseCutFence
namespace S8S10.PortOrigin.RepeatedSecondPublicAnn
open RepeatedSource (source)
open RepeatedBirthPublicComm (reader)
open RepeatedSecondAnnReport (state graph key exposure rows exposed no_extra no_grouped no_birth)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem no_return : MultiOwnerBodyReturn.fromKey source graph key = none := rfl
private theorem no_residual : GroupedResidualPins.decode graph key = none := rfl
private theorem no_eager : EagerBodyPins.decode graph key = none := rfl
private theorem no_returns : ¬ BinderReturnReference.returns source graph key ps table := by
  rintro ((⟨⟨f,found,_⟩,_⟩ | ⟨p,_,found,_⟩) | ⟨f,_,_,_,_,_,found,_⟩)
  · rw [no_return] at found; cases found
  · have absent : IdentityCallerWindow.decode source graph key = none := rfl
    rw [absent] at found; cases found
  · rw [no_return] at found; cases found

private theorem input_no_cross :
    ¬ PositiveReportSupport.OffDiagonal InputGraphSocketBindings.computed source graph key := by
  rintro ⟨ps,table,⟨ct,e,found,_,rfl⟩,i,j,off,occupied⟩
  cases Option.some.inj (exposed.symm.trans found)
  rw [show InputGraphBindingLookup.input source ct = Source.binderAt source from
    funext (InputGraphBindingLookup.input_eq ct)] at occupied
  change BindingChoice.binding rows i j at occupied
  simp [BindingChoice.binding,RepeatedSecondAnnReport.cell,off] at occupied

/-- All original raw branches, including incomplete observations, are
cross-free at the actual 40/37 contact. No chosen ANN enters the argument. -/
theorem no_raw_cross : ¬ PositiveReportSupport.OffDiagonal GeneralPortReference.raw source graph key := by
  rintro ⟨ps,table,((((((early|copied)|local_)|later)|body)|sp)|extra),i,j,off,occupied⟩
  · change BinderReturnReference.reports source graph key ps table at early
    rcases early with (((native_|input_)|grouped)|ret)
    · rcases native_ with native_ | ⟨_,p,_,_,_,found,_⟩
      · exact RepeatedSecondAnnCells.native_no_cross ⟨ps,table,native_,i,j,off,occupied⟩
      · rw [no_birth] at found; cases found
    · exact input_no_cross ⟨ps,table,input_,i,j,off,occupied⟩
    · obtain ⟨_,_,_,found,_⟩ := grouped
      rw [no_grouped] at found; cases found
    · exact no_returns ret
  · exact RepeatedSecondAnnCells.copied_no_cross ⟨ps,table,copied,i,j,off,occupied⟩
  · have window : LampingBinderCut.window graph key = some
        (SingleUseCutFence.window (RepeatedSource.siteX false) (RepeatedSource.siteF false) (RepeatedSource.siteF true)) := rfl
    exact SingleUseCutFence.no_cross window (by decide) ⟨ps,table,local_,i,j,off,occupied⟩
  · obtain ⟨_,_,found,_⟩ := later
    rw [no_residual] at found; cases found
  · obtain ⟨_,_,_,_,_,found,_⟩ := body
    rw [no_eager] at found; cases found
  · rcases sp with ⟨_,_,found,_⟩ | ⟨_,_,_,_,found,_⟩ <;>
      rw [no_grouped] at found <;> cases found
  · obtain ⟨_,_,found,_⟩ := extra
    rw [no_extra] at found; cases found

theorem public_choice : SourceTableSemantics.Justifies reader source state 40 37 true :=
  RepeatedSecondAnnReport.first_public_iff_no_cross.mpr no_raw_cross

theorem no_raw_comm : ¬ SourceReportSchedules.Selects GeneralPortReference.raw source graph key false := by
  rintro ⟨ps,table,reported,selected⟩
  have occupied := (((BindingChoice.select_eq_some_iff ..).mp selected).2 false).mpr rfl false true
  exact no_raw_cross ⟨ps,table,reported,false,true,by decide,occupied.mp (Patch.supports_comm false true)⟩

def move : Trace.Move := ⟨40,37,.dupPos,.dupNeg⟩
def frame := RepeatedSuffixCandidate.frame state move
def after := RepeatedSuffixCandidate.advance state move

theorem public_ann : SourceTableSemantics.Fires reader source state frame after := by
  have live : ActiveAt nativeSignature state.net 40 37 .dupPos .dupNeg := by
    unfold ActiveAt Net.HasWire
    decide +kernel
  have edge : RefFire (fun _ _ _ => true) state frame after := .fire live (by rfl)
  apply SourceTableSemantics.of_justified edge
  intro b hit
  change some true = some b at hit
  cases hit
  exact public_choice

theorem public_prefix : ∃ fs, Schedule.Trace (SourceTableSemantics.Fires reader source)
    fs RepeatedTrace.initial after ∧ fs.length = 12 := by
  obtain ⟨fs,pre,len⟩ := RepeatedFirstPublicAnn.public_prefix
  exact ⟨fs ++ [frame],pre.append (.cons public_ann .nil),by simp [len]⟩

/-- The already-checked 39-step halting candidate now has two remaining
public-report obligations. All pre-states stay exactly as originally fixed. -/
theorem remaining_reports_iff : RepeatedSuffixCandidate.RemainingReports ↔
    RepeatedSuffixCandidate.Paid after RepeatedSuffixCandidate.moves.tail.tail := by
  rw [RepeatedFirstPublicAnn.remaining_reports_iff]
  change (∀ x ∈ (state,40,37) :: RepeatedSuffixCandidate.requests after RepeatedSuffixCandidate.moves.tail.tail,
    SourceTableSemantics.Justifies reader source x.1 x.2.1 x.2.2 true) ↔ _
  constructor
  · intro paid x mem
    exact paid x (List.mem_cons_of_mem _ mem)
  · intro paid x mem
    rcases List.mem_cons.mp mem with rfl | tail_
    · exact public_choice
    · exact paid x tail_

theorem remaining_ids :
    (RepeatedSuffixCandidate.requests after RepeatedSuffixCandidate.moves.tail.tail).map (fun x => (x.2.1,x.2.2)) =
      [(58,59),(65,66)] := by decide +kernel
end S8S10.PortOrigin.RepeatedSecondPublicAnn
