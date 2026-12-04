import S8S10.GeneralPortSafety
import S8S10.GeneralPortSnapshots
import S8S10.GeneralPortBaseSafety
import S8S10.GateLegacySeparation
import S8S10.GeneralPortReference

namespace S8S10.PortOrigin.GeneralPortProfile

open GroupedSelfLive (src)
open GatePlacementCoverage (core table)
open SourceReportSchedules (Selects)
open ProducerBindingTransport (Key)
open PositiveReportSupport (confirmed)
open GeneralPortSafety (extra)

abbrev missing := GeneralPortAuditData.missing

abbrev legacy := GeneralPortAuditData.legacy

def test (A : Placement) := GeneralPortAuditData.profile A (table (core A))

set_option maxRecDepth 100000
theorem all_masks (A : Placement) : test A = true := (Bool.and_eq_true_iff.mp (GeneralPortAuditFinite.all_masks A)).2

/-- Every decoded native contact, on every placement of this term, has a
    positive *joint* source reading. A true bit additionally requires the
    independent, all-history incompatibility of both off-diagonal cells. -/
theorem decoded (mem : (some k,b) ∈ table (core A)) (id_ : PortHistoryDecoder.decode (compileRoot A src) k = some q) :
    Selects (confirmed extra) src (compileRoot A src) k b := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all_masks A)).1).1 (some k,b) mem
  have ok : GeneralPortSnapshots.witness q b = true := by simpa [id_] using h
  have yes := (PortHistorySelection.raw_iff id_).mpr (GeneralPortSnapshots.sound ok)
  cases b with
  | false => exact PositiveReportSupport.comm_iff.mpr yes
  | true => exact PositiveReportSupport.ann_iff.mpr ⟨yes,GeneralPortSafety.safe A mem⟩

/-- These are precisely the contacts for which the recursive port decoder
    needs another source reader: three named entries on each frozen-outer
    placement, none on the other thirty-two. -/
theorem frontier (A : Placement) : (table (core A)).filter (missing A) = (table (core A)).take (if (core A).1 then 0 else 3) :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all_masks A)).1).2

/-- The older union may emit partial reports even without selecting ANN.
    Every such report is accounted for by a common-cut or scope-separation
    argument, independently of the two snapshots used to find the witnesses. -/
theorem old_clear (mem : (some k,true) ∈ table (core A)) :
    ¬ PositiveReportSupport.OffDiagonal SparseReferenceSchedules.raw src (compileRoot A src) k := by
  have ok : legacy (compileRoot A src) k = true := by
    simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp (all_masks A)).2 (some k,true) mem
  rcases Bool.or_eq_true_iff.mp ok with scopeOk | cut
  · exact GeneralPortBaseSafety.no_old_cross GroupedSelfLive.closed scopeOk
  · exact GateLegacySeparation.sound GroupedSelfLive.closed cut

theorem selected (mem : (some k,b) ∈ table (core A)) (id_ : PortHistoryDecoder.decode (compileRoot A src) k = some q) :
    ∀ d, Selects GeneralPortReference.meaning src (compileRoot A src) k d ↔ d = b := by
  have yes := decoded mem id_
  have chosen : Selects GeneralPortReference.meaning src (compileRoot A src) k b := by
    cases b with
    | false => exact ReportUnionTrace.comm_iff.mpr (.inr yes)
    | true => exact ReportUnionTrace.ann_iff.mpr (.inr ⟨yes,old_clear mem⟩)
  exact fun d => ⟨fun h => PositiveReportSupport.consistent GeneralPortReference.raw h chosen,fun eq => eq ▸ chosen⟩

/-- Count the individual contact occurrences, with each of the 64 input
    markings counted once. Repeated keys on different inputs stay distinct. -/
def missingCount (A : Placement) := if (core A).1 then 0 else 3

theorem counts (A : Placement) : ((table (core A)).filter (missing A)).length = missingCount A ∧
    (table (core A)).length = GatePlacementCoverage.fanCount (core A) := by
  have len := (GatePlacementCoverage.table_properties (core A)).1
  refine ⟨?_,len⟩
  rw [frontier,List.length_take,len]
  unfold missingCount
  generalize core A = c
  rcases c with ⟨a,b,d⟩
  cases a <;> cases b <;> cases d <;> decide

theorem total_counts :
    ((AffinePlacements.markings src).map (fun m => GatePlacementCoverage.fanCount (core (AffinePlacements.place m)))).sum = 288 ∧
    ((AffinePlacements.markings src).map (fun m => missingCount (AffinePlacements.place m))).sum = 96 := by decide +kernel

end S8S10.PortOrigin.GeneralPortProfile
