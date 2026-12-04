import S8S10.OperandReference

namespace S8S10.PortOrigin.SameOperandShape

open GroupedSelfLive (src closed)
open GateOperandSource (operandVar row snapshot)
open LampingProjection (encode)
open Lamping.AG (ActualNet Boundary)
open SourceReportSchedules (Selects)
open GroupedConservativeAudit (g)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

abbrev frozenKey := FrozenSevenContacts.name (.window .final_)

def outerColumn (j : Bool) : Development.Mark := ⟨BodyPlacementGap.gate,[GroupedResidualPins.outerUse j]⟩
def frozenTickets : GroupedLambdaSockets.Sockets :=
  ⟨⟨[row false],[row true]⟩,⟨[outerColumn false],[outerColumn true]⟩⟩

theorem frozen_decoded : GateOperandFront.decode g frozenKey = some frozenTickets := by decide +kernel

theorem mixed_decoded : GateOperandFront.decode BodyPlacementGap.g BodyPlacementGap.producer =
    some GateOperandSource.tickets := GateOperandFront.at_producer BodyPlacementGap.place (by decide +kernel)

def axis (i j : Bool) : List GateOperandSource.Wire :=
  if i = j then [(operandVar i false,row i),(operandVar i true,row i)] else []

theorem frozen_source (i j : Bool) :
    GateOperandSource.observe src snapshot frozenTickets i j = some (axis i j) := by
  cases i <;> cases j <;> decide +kernel

abbrev meanings := PositiveReportSupport.confirmed (GateOperandSource.reports GateOperandFront.decode)

/-- The very same port decoder and lexical rule, with no other reports,
    yield opposite decisions. Different usage tickets on the negative arm
    group the same four variable occurrences in two different ways. -/
theorem decisions :
    (∀ d, Selects meanings src BodyPlacementGap.g BodyPlacementGap.producer d ↔ d = false) ∧
    (∀ d, Selects meanings src g frozenKey d ↔ d = true) := by
  have comm := GateOperandSource.comm_of_decode mixed_decoded
  have ann : Selects meanings src g frozenKey true := by
    apply PositiveReportSupport.ann_iff.mpr
    refine ⟨GateOperandSource.raw_selects_iff.mpr ⟨_,_,_,frozen_decoded,SparseGroupedSource.ran,by decide +kernel⟩,?_⟩
    apply OperandForkSeparation.no_cross frozen_decoded
    intro i j ne
    cases i <;> cases j <;> first | contradiction | decide +kernel
  exact ⟨fun d => ⟨fun h => PositiveReportSupport.consistent _ h comm,fun e => e ▸ comm⟩,
    fun d => ⟨fun h => PositiveReportSupport.consistent _ h ann,fun e => e ▸ ann⟩⟩

/-- A single reachable upstream graph witnesses BOTH choices at the same
    marked snapshot. No change of lexical owner, graph labelling or schedule
    is used to distinguish the two observations. -/
theorem common_graph : ∃ G : ActualNet (Boundary (encode src)),
    Lamping.AG.GraphReachable (ActualNet.initial (encode src)) G ∧
    let edge := fun v a => ∃ es, LampingBindingCursor.LexicalLoop G.net (.inl ()) v a es
    ∀ i j, OperandAccess.view edge src snapshot GateOperandSource.tickets i j = some [(operandVar i j,row i)] ∧
      OperandAccess.view edge src snapshot frozenTickets i j = some (axis i j) := by
  obtain ⟨G,reach,m⟩ := SparseGroupedReplay.family_graph closed SparseGroupedReplay.frozen_family SparseGroupedSource.ran
  refine ⟨G,reach,fun i j => ?_⟩
  have read (k) := (OperandAccess.matched G _ m src k).2.1
  exact ⟨(congrFun (congrFun (read _) i) j).trans (GateOperandSource.exact_cells i j),
    (congrFun (congrFun (read _) i) j).trans (frozen_source i j)⟩

end S8S10.PortOrigin.SameOperandShape
