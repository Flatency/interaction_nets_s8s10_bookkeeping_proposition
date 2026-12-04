import S8S10.LampingReferenceSearch
import S8S10.DynamicCopySockets
import S8S10.LampingNeededExpansion
import S8S10.LampingReadbackConstruction
import S8S10.AffinePlacements

namespace S8S10.PortOrigin.EagerCopyPortConstruction

open Source (Addr)
open Development (Marked)
open CompletePortLamping (Arm PortMap)
open FiniteSourceHistory (run initial)

/-- A new fan attached to an ordinary application's operand or return.
    Its principal and its two branches must come from this native copy patch. -/
def region (t : Term) (g : Net Tag) (positive : Bool) (p : CommRowSourceHistory.Producer)
    (xs : List Addr) (s : Marked) (i : Bool) : Option Addr := do
  let .output act slot _ _ := p | none
  guard (act == actionOf .dupPos .app false)
  let rhs ← TotalProducerHistory.rhs act
  guard (rhs.nodes.lookup slot == some (if positive then Tag.dupPos else Tag.dupNeg))
  let tree ← CommRowSourceHistory.old t g p
  let cut ← xs.getLast?
  let before ← run (initial t) xs.dropLast
  DynamicCopySockets.root g before s cut tree i

def arm : PortMap := fun t g positive p xs s i =>
  (region t g positive p xs s i).map fun q v _ => q.isPrefixOf v

/-- Prefer the established fork and frozen-operand readings. Only the
    producing patch of this arm is inspected when they supply no region. -/
def ports : PortMap := fun t g positive p xs s i =>
  (OmegaCommHistories.base t g positive p xs s i).orElse fun _ => arm t g positive p xs s i

theorem at_vertex {id : Nat} (name : CompleteMeetingKeys.vertex t r id tag = some p) :
    CommRowSourceHistory.old t r.initialNet p = SocketCausality.atNode r id tag :=
  (CompleteMeetingKeys.legacy_eq name).symm

/-- Recover the emitting patch, local output slot and both source substitution
    parents of a region, without access to the fan on the other end. -/
theorem region_iff : region t g pol p xs s i = some q ↔
    ∃ slot l r rhs tree cut before pin,
      p = .output (actionOf .dupPos .app false) slot l r ∧
      TotalProducerHistory.rhs (actionOf .dupPos .app false) = some rhs ∧
      rhs.nodes.lookup slot = some (if pol then Tag.dupPos else Tag.dupNeg) ∧
      CommRowSourceHistory.old t g p = some tree ∧ xs.getLast? = some cut ∧
      run (initial t) xs.dropLast = some before ∧ DynamicCopySockets.pin g tree i = some pin ∧
      pin.resolve before s cut = some q := by
  cases p with
  | input x => simp [region]
  | output act slot l r =>
    by_cases eq : act = actionOf .dupPos .app false
    · subst act
      cases patch : TotalProducerHistory.rhs (actionOf .dupPos .app false) with
      | none => simp [region,patch,guard,failure]
      | some rhs =>
        by_cases tag : rhs.nodes.lookup slot = some (if pol then Tag.dupPos else Tag.dupNeg)
        all_goals simp [region,patch,tag,guard,failure,DynamicCopySockets.root,Option.bind_eq_some_iff]
    · simp [region,eq,guard,failure]

namespace Duplicate

open FrozenBetaSimulation.LambdaSpine (duplicatedSelf self_reported)
open LampingNeededExpansion.Duplicate (closed value)
open LampingReferenceSearch (checked? checked_sound)
open LampingCommCriterion (reports reader)
open LampingPublicCriterion (retained)

def witness (A : Placement) :=
  checked? ports FrontCopyFanHistory.compareRequests A duplicatedSelf 1 25

def test (A : Placement) : Bool := (witness A).any fun z =>
  (z.past.reverse.filterMap (·.action.pairing)) == [false,true,true] &&
    (Readback.graphRoot? (graphOf z.net) == some value &&
      LampingReadbackConstruction.retainedRead (retained z) 36 == some (LampingProjection.encode value))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem finite : (AffinePlacements.markings duplicatedSelf).all (fun m => test (AffinePlacements.place m)) = true := by
  decide +kernel

private theorem every (A : Placement) : test A = true := by
  obtain ⟨m,member,eq⟩ := AffinePlacements.covers duplicatedSelf A
  have h := List.all_eq_true.mp finite m member
  simpa only [test,witness,checked?,refInit,eq] using h

/-- All 16 assignments to the four application occurrences have a whole-net
    halt with these three independently confirmed decisions. Assignments
    away from an actual occurrence are immaterial. -/
theorem constructed (A : Placement) :
    ∃ z, witness A = some z ∧ CompleteKeySpecification.Halt (reports ports) A duplicatedSelf z.past.reverse z ∧
      z.past.reverse.filterMap (·.action.pairing) = [false,true,true] ∧
      Readback.graphRoot? (graphOf z.net) = some value ∧
      LampingReadbackConstruction.retainedRead (retained z) 36 = some (LampingProjection.encode value) ∧
      duplicatedSelf.NormalFormOf value := by
  obtain ⟨z,hit,ok⟩ := (Option.any_eq_true _ _).mp (every A)
  obtain ⟨fans,roots⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨root,ag⟩ := Bool.and_eq_true_iff.mp roots
  exact ⟨z,hit,(checked_sound closed hit).1,beq_iff_eq.mp fans,beq_iff_eq.mp root,beq_iff_eq.mp ag,self_reported.2.1⟩

/-- Reordering active pairs may change the log. Every permitted maximal
    schedule reads the same normal form with the witness's native length. -/
theorem any_schedule (A : Placement)
    (path : Schedule.MaximalRun (Schedule.Unlabelled (SourceTableSemantics.Fires (reader ports) duplicatedSelf))
      (refInit A duplicatedSelf) out) :
    ∃ z u, witness A = some z ∧ out = some (z.past.length,u) ∧ retained u = retained z ∧
      ReadsRoot u.net value ∧
      LampingReadbackConstruction.retainedRead (retained u) 36 = some (LampingProjection.encode value) ∧
      duplicatedSelf.NormalFormOf value := by
  obtain ⟨z,hit,_,_,root,ag,nf⟩ := constructed A
  obtain ⟨u,eq,dec,bare⟩ := LampingReferenceSearch.schedules closed hit path
  have seen : Readback.graphRoot? (graphOf u.net) = some value := by rw [bare,root]
  exact ⟨z,u,hit,eq,dec,(Readback.graphRoot_spec (graphOf u.net) value).mpr seen,by rwa [dec],nf⟩

/-- On every schedule the retained graph's AG readback has exactly the
    upstream needed evaluator's value and admits its physical address queries. -/
theorem upstream (A : Placement)
    (path : Schedule.MaximalRun (Schedule.Unlabelled (SourceTableSemantics.Fires (reader ports) duplicatedSelf))
      (refInit A duplicatedSelf) out) :
    ∃ k u, out = some (k,u) ∧
      AddressLampingPaths.Certificate duplicatedSelf (LampingReadbackConstruction.query (retained u) 36) ∧
      ∃ h : Lamping.Lambda.HasNF (LampingProjection.encode duplicatedSelf),
        LampingReadbackConstruction.retainedRead (retained u) 36 = some (NeededResultSpec.result closed h) := by
  obtain ⟨_,u,_,ended,_,_,ag,nf⟩ := any_schedule A path
  obtain ⟨h,result⟩ := (NeededResultSpec.graph_result_iff closed).mp ((LampingProjection.lampingResult_iff closed).mpr nf)
  exact ⟨_,u,ended,LampingReadbackConstruction.certificate closed nf ag,h,by rwa [result]⟩

abbrev eagerOperand := AffinePlacements.place [[.arg,.body]]

private def second (z : RefState) := (TraceSourceJoin.contacts [] z.past.reverse)[1]?

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem changed :
    (ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 25 (refInit eagerOperand duplicatedSelf)).any
      (fun z => (second z).any fun c => (LampingReferenceSearch.lookup OmegaCommHistories.base duplicatedSelf 1
        c.state c.positive c.negative).isNone &&
        LampingReferenceSearch.lookup ports duplicatedSelf 1 c.state c.positive c.negative == some true) = true := by
  decide +kernel

/-- On the actual second crossing with just the operand body made eager, no
    source history could justify either answer for the old arm map. The new
    map justifies ANN there. Both claims concern the very same native contact. -/
theorem repaired :
    ∃ z c, ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 25 (refInit eagerOperand duplicatedSelf) = some z ∧
      (TraceSourceJoin.contacts [] z.past.reverse)[1]? = some c ∧
      (∀ d, ¬ SourceTableSemantics.Justifies (reader OmegaCommHistories.base) duplicatedSelf c.state c.positive c.negative d) ∧
      SourceTableSemantics.Justifies (reader ports) duplicatedSelf c.state c.positive c.negative true := by
  obtain ⟨z,done_,next⟩ := (Option.any_eq_true _ _).mp changed
  obtain ⟨c,log,seen⟩ := (Option.any_eq_true _ _).mp next
  obtain ⟨old,new_⟩ := Bool.and_eq_true_iff.mp seen
  have exhausted : FiniteSourceHistory.check (fun _ => true) 1 (initial duplicatedSelf) = true := by decide +kernel
  refine ⟨z,c,done_,log,?_,LampingReferenceSearch.lookup_sound closed (beq_iff_eq.mp new_)⟩
  intro d h
  have contrary := (LampingReferenceSearch.lookup_exact closed exhausted).mpr h
  simp only [contrary,Option.isNone_some,Bool.false_eq_true] at old

end Duplicate

end S8S10.PortOrigin.EagerCopyPortConstruction
