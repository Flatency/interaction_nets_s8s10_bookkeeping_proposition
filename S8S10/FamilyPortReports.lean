import S8S10.FamilyWindowCuts
import S8S10.LampingObservableBlocks
import S8S10.ReachablePortAgreement

namespace S8S10.PortOrigin.FamilyPortReports

open Lamping
open LampingProjection (encode)
open LampingPortContinuation (script)
open LampingExactFamilyReplay (blocks)
open FamilyWindowCuts (Boundaries)
open PortHistory (Decoder History sourceRead)
open SourceReportSchedules (Reports Selects reader)
open PositiveReportSupport (confirmed OffDiagonal)

/-- Pure source specification for graph-observable windows. The only cuts
    allowed are between whole developments. It refers to no graph run, port
    table result, or BK decision when checking where a cut may occur. -/
def raw (D : Decoder) : Reports := fun t g k ps w =>
  ∃ q s, D g k = some q ∧ ∃ h : History t q ps s,
    (∃ (dst : Lambda.Term) (req : Lambda.ParallelHistory (encode t) dst),
      Lambda.CompleteDerivation req ∧ Boundaries h (blocks req)) ∧ (h.read (sourceRead t)).Emits w

theorem source (hit : raw D t g k ps w) : PortHistorySelection.raw D t g k ps w := by
  obtain ⟨q,s,dec,h,_,rows⟩ := hit
  exact ⟨q,s,dec,h,rows⟩

/-- The comparison is per literal ordered table and per literal source
    script. The four ports are read at their own marked checkpoints.
    Both directions hold before confirmation and on nonnormalizing terms. -/
theorem exact (ct : t.Closed) : ActualPortReports.raw D t g k ps w ↔ raw D t g k ps w := by
  constructor
  · rintro ⟨q,dec,G,v,a,x,ys,s,h,tab,rfl,rd,emits⟩
    obtain ⟨idx,p⟩ := rd.point
    subst ys
    obtain ⟨req,whole,trimmed,_⟩ := LampingObservableBlocks.of_point ct p
    exact ⟨q,s,dec,h,⟨_,req,whole,trimmed.symm ▸ (FamilyWindowCuts.from_reading rd).trimmed⟩,rd.exact ct ▸ emits⟩
  · rintro ⟨q,s,dec,h,⟨_,req,whole,cuts⟩,emits⟩
    obtain ⟨G,v,a,x,tab,rd,idx,source_⟩ := FamilyWindowCuts.complete ct req whole cuts
    exact ⟨q,dec,G,v,a,x,ps,s,h,tab,idx,rd,source_.symm ▸ emits⟩

theorem same (ct : t.Closed) : reader (confirmed (ActualPortReports.raw D)) t = reader (confirmed (raw D)) t := by
  funext r p n ps w
  simp only [reader,ConfirmedLampingSpec.confirmed_congr (fun _ _ => exact ct)]

theorem reachable (D : Decoder) :
    ReachablePortAgreement.Same (reader (confirmed (ActualPortReports.raw D))) (reader (confirmed (raw D)))
      ReachableSourceReference.closedInputs := by
  intro site d
  change SourceTableSemantics.Justifies _ site.term _ _ _ _ ↔ SourceTableSemantics.Justifies _ site.term _ _ _ _
  simp only [SourceTableSemantics.Justifies,same site.allowed]

end S8S10.PortOrigin.FamilyPortReports

