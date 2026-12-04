import S8S10.ReferenceCoverageVerdict

namespace S8S10.PortOrigin.ReferenceGroupedCopyRepair

open ThreeUseLocalDomain (source closed)
open EagerCopyPortConstruction (ports)
open LampingCommCriterion (reader reports)
open SourceTableSemantics (Fires Justifies)
open ReferenceCoverageVerdict (meeting copyKey)

private def multiUse (t : Term) (use : Source.Addr) : Bool :=
  (Source.binderAt t use).any fun owner => 2 < (Source.usesOf t owner).length

/-- Read one producer and one auxiliary. A source ticket selects its
    unique surviving lambda. The binder front admits these lambda roots,
    and the body front admits variables below the corresponding bodies. -/
def arm : CompletePortLamping.PortMap := fun t g positive p _ s i => do
  let tree ← CommRowSourceHistory.old t g p
  let axis ← GroupedLambdaSockets.front g tree (if positive then 0 else 1)
  let tickets := axis.get i
  guard (tickets.any fun m => m.copies.any (multiUse t))
  let copies ← tickets.mapM fun ticket => (GroupedLambdaSockets.unique t s ticket []).map Prod.fst
  return if positive then (fun _ a => copies.contains a)
    else (fun v _ => copies.any fun a => (a ++ [Branch.body]).isPrefixOf v)

def extend : CompletePortLamping.PortMap := fun t g positive p xs s i =>
  (ports t g positive p xs s i).orElse fun _ => arm t g positive p xs s i

theorem keeps (found : ports t g pol p xs s i = some test) :
    extend t g pol p xs s i = some test := by simp [extend,found]

/-- The extension agrees on every script and every producer of any input
    in which each source binder has at most two uses. -/
theorem binary (two : ∀ v b, Source.binderAt t v = some b → (Source.usesOf t b).length ≤ 2) :
    extend t g pol p xs s i = ports t g pol p xs s i := by
  have small (v : Source.Addr) : multiUse t v = false := by
    cases own : Source.binderAt t v with
    | none => simp [multiUse,own]
    | some b => simp [multiUse,own,Nat.not_lt.mpr (two v b own)]
  have absent : arm t g pol p xs s i = none := by
    cases treeEq : CommRowSourceHistory.old t g p with
    | none => simp [arm,treeEq]
    | some tree =>
      cases axisEq : GroupedLambdaSockets.front g tree (if pol then 0 else 1) with
      | none => simp [arm,treeEq,axisEq]
      | some axis => simp [arm,treeEq,small,guard,failure]
  simp [extend,absent]

private def afterBeta := (FiniteSourceHistory.run (FiniteSourceHistory.initial source) [[]]).get (by decide +kernel)
def upperTable := ProducerShellRows.fastTable afterBeta
  (CompletePortLamping.ports extend source meeting.initialNet copyKey [[]] afterBeta)

/-- On the first source contraction, the diagonal groups contain one and
    two distinct bound occurrences. Both crossed cells are observed empty. -/
theorem upper_report :
    CommRowSourceHistory.reports extend source meeting.initialNet copyKey [[]] upperTable ∧
    (∀ i j, (upperTable i j).map List.length = some (if i = j then if i then 2 else 1 else 0)) ∧
    Justifies (reader extend) source meeting 12 13 true := by
  refine ⟨(CommRowSourceHistory.lexical_iff closed).mpr
    ⟨afterBeta,_,.base (by rfl) (by rfl) (Option.some_get _).symm,ProducerShellRows.fast_eq ..⟩,?_,?_⟩
  · intro i j
    cases i <;> cases j <;> decide +kernel
  · exact LampingReferenceSearch.lookup_sound closed
      (show LampingReferenceSearch.lookup extend source 3 meeting 12 13 = some true by decide +kernel)

abbrev value := Term.lam (.var 0)
def witness (A : Placement) := LampingReferenceSearch.checked? extend FrontCopyFanHistory.compareRequests A source 3 12

private def test (A : Placement) := (witness A).any fun z =>
  z.past.reverse.filterMap (·.action.pairing) == [true,true] &&
    (Readback.graphRoot? (graphOf z.net) == some value &&
      LampingReadbackConstruction.retainedRead (LampingPublicCriterion.retained z) 12 ==
        some (LampingProjection.encode value))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem marked : (AffinePlacements.markings source).all (fun m => test (AffinePlacements.place m)) = true := by
  decide +kernel

/-- All eight assignments of application polarities admit a whole-net halt
    with two confirmed cancellations and the identity at the root. -/
theorem all_placements (A : Placement) :
    ∃ z, witness A = some z ∧ CompleteKeySpecification.Halt (reports extend) A source z.past.reverse z ∧
      z.past.reverse.filterMap (·.action.pairing) = [true,true] ∧
      Readback.graphRoot? (graphOf z.net) = some value ∧
      LampingReadbackConstruction.retainedRead (LampingPublicCriterion.retained z) 12 =
        some (LampingProjection.encode value) := by
  obtain ⟨m,member,eq⟩ := AffinePlacements.covers source A
  have tested : test A = true := by
    simpa only [test,witness,LampingReferenceSearch.checked?,refInit,eq] using List.all_eq_true.mp marked m member
  obtain ⟨z,found,checked⟩ := (Option.any_eq_true _ _).mp tested
  obtain ⟨bits,other⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨bare,retained⟩ := Bool.and_eq_true_iff.mp other
  exact ⟨z,found,(LampingReferenceSearch.checked_sound closed found).1,beq_iff_eq.mp bits,
    beq_iff_eq.mp bare,beq_iff_eq.mp retained⟩

/-- Every live pair after an arbitrary admitted prefix of this term, at
    any placement, has exactly the ANN justification. -/
theorem every_contact (pre : Schedule.Trace (Fires (reader extend) source) fs (refInit A source) r)
    (atFan : HistoryOracle.LiveFan r p n) (d : Bool) :
    Justifies (reader extend) source r p n d ↔ d = true := by
  obtain ⟨z,_,halt,anns,_,_⟩ := all_placements A
  have unique := (SourceTraceDecisions.checks halt.1).mp (SourceTraceDecisions.checks_of_consistent
    (fun a b => BindingReportSupport.unique a b) halt.1)
  obtain ⟨_,answer,_,law,e,_⟩ := SourceTraceMeetings.find closed halt unique pre atFan
  have member : e.frame ∈ z.past.reverse :=
    Eq.mpr (congrArg (e.frame ∈ ·) e.split) (List.mem_append_right _ List.mem_cons_self)
  have bit : e.frame.action.pairing = some answer := by rw [e.action]; rfl
  have occurs : answer ∈ z.past.reverse.filterMap (·.action.pairing) :=
    List.mem_filterMap.mpr ⟨e.frame,member,bit⟩
  rw [anns] at occurs
  have ann : answer = true := by simpa using occurs
  simpa [ann,eq_comm] using law d

/-- Every admitted maximal schedule gives both the ordinary graph readback
    and the retained AG readback of the source normal form. -/
theorem every_schedule (A : Placement) (path : Schedule.MaximalRun
    (Schedule.Unlabelled (Fires (reader extend) source)) (refInit A source) out) :
    ∃ k z, out = some (k,z) ∧ k ≤ 12 ∧ ReadsRoot z.net value ∧
      LampingReadbackConstruction.retainedRead (LampingPublicCriterion.retained z) 12 =
        some (LampingProjection.encode value) ∧ source.NormalFormOf value := by
  obtain ⟨z,found,_,_,bare,ag⟩ := all_placements A
  obtain ⟨u,result,same,graph⟩ := LampingReferenceSearch.schedules closed found path
  refine ⟨_,u,result,(LampingReferenceSearch.checked_sound closed found).2,?_,?_,ThreeUseLocalDomain.normalizes⟩
  · apply (Readback.graphRoot_spec (graphOf u.net) value).mpr
    rwa [graph]
  · rwa [same]

end S8S10.PortOrigin.ReferenceGroupedCopyRepair
