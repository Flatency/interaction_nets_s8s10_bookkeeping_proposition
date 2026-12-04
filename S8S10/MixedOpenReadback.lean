import S8S10.MixedOpenSourceWires
import S8S10.MixedTerminalDecision
import S8S10.OpenBindingObservation
import S8S10.OpenSurveyTransport
import S8S10.MixedPartialExposure

namespace S8S10.PortOrigin.MixedOpenReadback

open MixedGroupedAlternative (meet)
open MixedGroupedCounterexample (source placement)
open MixedLateBinding (binderPath varPath)
open MixedOpenPorts (binderId)
open OpenBindingObservation (Role Hit Wire rootProbe wires)
open Branch (body fn arg)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

/-- This pre-step observation only uses the 47 frames already taken.
    The root probe masks the two keys at the open meeting. -/
def read := rootProbe meet.net (ResidualRequests.keyAt meet) 93 82 32

theorem same_context : MixedOpenPorts.cut meet.net 93 82 = MixedOpenPorts.context := by
  decide +kernel

private def replayKey (id : Nat) :=
  (ResidualRequests.history (SourceForkRequests.lookup placement source) meet.past id).map
    fun d => (d.owner,d.base.cut)

private theorem replay : ResidualRequests.keyAt meet = replayKey := by
  funext id
  unfold ResidualRequests.keyAt replayKey
  rw [NativeResidualRequests.requestAt_history MixedGroupedCounterexample.closed MixedGroupedAlternative.original_prefix.steps]

theorem hits (row col : Bool) :
    read .binder (binderPath row) = some ⟨row,[binderId row,18]⟩ ∧
    read .occurrence (varPath row col) = some ⟨col,[binderId row,18]⟩ := by
  simp only [read,replay]
  cases row <;> cases col <;> decide +kernel

private def armPath (col : Bool) : Source.Addr := [if col then arg else fn,arg]

/-- Only two lambda heads and four variable leaves are observed. Other
    subterms can still have beta redexes. No binding relation is supplied. -/
def Exposes (t : Term) : Prop :=
  ∀ row : Bool, ∃ b, Source.subtermAt t (binderPath row) = some (.lam b) ∧
    ∀ col : Bool, Source.subtermAt b (armPath col) = some (.var 0)

theorem cell {s : Development.Marked} (seen : Exposes s.erase) (row col : Bool) :
    ∃ w ∈ wires read s row col, w.occurrence = varPath row col ∧ w.binder = binderPath row := by
  obtain ⟨b,lam,vars⟩ := seen row
  have leaf := vars col
  have index : (armPath col).count .body = 0 := by cases col <;> decide
  have binding := Source.binderAt_of_body_index lam (index ▸ leaf)
  have var : Source.subtermAt s.erase (varPath row col) = some (.var 0) := by
    rw [show varPath row col = binderPath row ++ .body :: armPath col from rfl,
      OpenBindingObservation.subterm_append lam]
    exact leaf
  exact OpenBindingObservation.witness var lam binding (hits row col).1 (hits row col).2 rfl rfl

/-- A witness in every cell suffices even if unobserved syntax is present.
    The proof never interprets a failed traversal as an empty binding. -/
theorem requires_comm {s : Development.Marked} (seen : Exposes s.erase) (bit : Bool) :
    PreservesBinding (fun i j => ∃ w, w ∈ wires read s i j) bit ↔ bit = false := by
  have full (i j : Bool) : ∃ w, w ∈ wires read s i j := by
    obtain ⟨w,mem,_⟩ := cell seen i j
    exact ⟨w,mem⟩
  cases bit
  · simp [PreservesBinding,Patch.supports_comm,full]
  · constructor
    · intro fits
      have := (fits false true).mpr (full false true)
      contradiction
    · intro h; contradiction

theorem source_and_terminal (seen : Exposes s.erase) (adequate : ReferenceAdequate meaning o ResidualRequestReadback.observation)
    (atMeeting : Schedule.Steps (RefStep o) k (refInit placement source) meet) :
    PreservesBinding (fun i j => ∃ w, w ∈ wires read s i j) (o meet 93 82) :=
  (requires_comm seen _).mpr (MixedTerminalDecision.requires_comm adequate atMeeting)

/-- At this genuine intermediate source state, the unkeyed exterior
    observation enumerates precisely four wires. Their copy-history
    coordinates agree with the actual binder and demand sockets. -/
theorem partial_cells :
    MixedOpenSourceWires.wires MixedPartialExposure.exposed =
      some [MixedOpenSourceWires.witness false false,MixedOpenSourceWires.witness false true,
        MixedOpenSourceWires.witness true false,MixedOpenSourceWires.witness true true] ∧
    ∀ i j, MixedCopyCoordinates.coordinates MixedPartialExposure.exposed (varPath i j) = some (i,j) ∧
      MixedCopyCoordinates.rowAt MixedPartialExposure.exposed (binderPath i) = some i := by
  refine ⟨by decide +kernel,?_⟩
  intro i j
  cases i <;> cases j <;> decide +kernel

theorem before_normal_form :
    FiniteSourceHistory.run (FiniteSourceHistory.initial source) MixedPartialExposure.moves = some MixedPartialExposure.exposed ∧
    (∃ u, MixedPartialExposure.exposed.erase.Beta u) ∧
    BindingChoice.select (MixedOpenSourceWires.probe MixedPartialExposure.exposed) = some false ∧
    ∀ bit, PreservesBinding (fun i j => ∃ w, w ∈ wires read MixedPartialExposure.exposed i j) bit ↔ bit = false := by
  refine ⟨MixedPartialExposure.legal,MixedPartialExposure.can_step,?_,requires_comm MixedPartialExposure.exposes⟩
  apply BindingChoice.select_by_occupancy
  · intro i j
    simp [MixedOpenSourceWires.probe,partial_cells.1]
  · intro i j
    cases i <;> cases j <;> simp [BindingChoice.binding,MixedOpenSourceWires.probe,partial_cells.1,
      MixedOpenSourceWires.witness,Patch.supports_comm,MixedOpenPorts.Socket.endpoint]

end S8S10.PortOrigin.MixedOpenReadback
