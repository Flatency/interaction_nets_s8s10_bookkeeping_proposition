import S8S10.GeneralPortAuditFinite

namespace S8S10.PortOrigin.GeneralPortSafety

open GroupedSelfLive (src closed)
open GatePlacementCoverage (table core)
open PositiveReportSupport (OffDiagonal)
open ProducerBindingTransport (Key)
open SparseForkSeparation (separated)

abbrev extra := PortHistory.reports PortHistory.sourceRead PortHistoryDecoder.decode

abbrev clear := GeneralPortSnapshots.clear

/-- Either there is no reading or every pair of terminal tickets in opposite
    arms has incompatible original uses. Every intermediate history is allowed. -/
theorem no_cross (test : clear t g k = true) : ¬ OffDiagonal extra t g k := GeneralPortSnapshots.no_cross test

def test (A : Placement) := (table (core A)).all fun e =>
  !e.2 || e.1.any (clear src (compileRoot A src))

set_option maxRecDepth 100000

/-- Check all actual compiled input graphs, with the complete unnumbered
    producer keys from the native table. Each test depends only on the
    decoder and on the original lexical fork partition. -/
theorem all_masks (A : Placement) : test A = true := (Bool.and_eq_true_iff.mp (GeneralPortAuditFinite.all_masks A)).1

theorem safe (A : Placement) (mem : (some k,true) ∈ table (core A)) : ¬ OffDiagonal extra src (compileRoot A src) k := by
  have test_ := List.all_eq_true.mp (all_masks A) (some k,true) mem
  exact no_cross (by simpa using test_)

private theorem overlap (b : Bool) : (GateOperandPlacements.entries b).all (fun e => (table (true,b,false)).contains (some e.1,e.2)) = true := by
  cases b <;> decide +kernel

/-- The earlier sixteen-placement schedule lists the same named entries,
    irrespective of the order in which enabled contacts were taken. -/
theorem declared (marks : BodyPlacementAudit.expected A = true)
    (mem : (k,true) ∈ GateOperandPlacements.entries (A GateOperandPlacements.argumentBody)) :
    ¬ OffDiagonal extra src (compileRoot A src) k := by
  have parts := Bool.and_eq_true_iff.mp marks
  have gate : A BodyPlacementGap.gate = false := by simpa using parts.2
  have same : core A = (true,A GateOperandPlacements.argumentBody,false) := by simp [core,parts.1,gate]
  apply safe A
  rw [same]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (overlap _) (k,true) mem)

theorem inner (marks : BodyPlacementAudit.expected A = true) :
    ¬ OffDiagonal extra src (compileRoot A src) GateOperandSchedules.inner := by
  apply declared marks
  cases A GateOperandPlacements.argumentBody <;> simp [GateOperandPlacements.entries]

theorem copiedInner (marks : BodyPlacementAudit.expected A = true) (body : A GateOperandPlacements.argumentBody = false) (b : Bool) :
    ¬ OffDiagonal extra src (compileRoot A src) (GateOperandPlacements.copiedInner b) := by
  apply declared marks
  cases b <;> simp [GateOperandPlacements.entries,body]

end S8S10.PortOrigin.GeneralPortSafety
