import S8S10.ProducerEventReflection
import S8S10.FiniteProducerJoin

namespace S8S10.PortOrigin.NativeProducerJoin

open ProducerScheduleCoverage (events name project)
open FrontCopyFanHistory (compareRequests)
open TraceSourceJoin (contacts)
open Schedule (Trace)

theorem events_append (path : Trace (RefFire o) xs r u) (ys : List Frame) :
    events r.past (xs ++ ys) = events r.past xs ++ events u.past ys := by
  induction path with
  | nil => rfl
  | cons edge _ ih =>
    have past := FixedReference.past_of_trace (Trace.cons edge .nil)
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] at past
    simp only [List.cons_append,events,← past,ih]

theorem events_length (past fs : List Frame) : (events past fs).length = fs.length := by
  induction fs generalizing past with
  | nil => rfl
  | cons f fs ih => simp only [events,List.length_cons,ih]

/-- Join two arbitrary finite native prefixes. Each reflected continuation
    preserves the order of the opposing events that it still has to perform.
    The two extended histories have the same multiset of detailed events. -/
theorem detailed (ct : t.Closed)
    (left : Trace (RefFire compareRequests) xs (refInit A t) r)
    (right : Trace (RefFire compareRequests) ys (refInit A t) u) :
    ∃ fs gs r' u', Trace (RefFire compareRequests) fs r r' ∧ Trace (RefFire compareRequests) gs u u' ∧
      graphOf (ProducerHistoryMachine.decode r') = graphOf (ProducerHistoryMachine.decode u') ∧
      (events [] (xs ++ fs)).Perm (events [] (ys ++ gs)) ∧
      (events r.past fs).Sublist (events [] ys) ∧ (events u.past gs).Sublist (events [] xs) := by
  have formed : ProducerEventDiamond.Formed [.neg] (graphOf (ProducerHistoryMachine.decode (refInit A t))) :=
    ⟨_,rfl,ProducerHistoryMachine.implementation.initialWF A t ct⟩
  obtain ⟨_,as_,bs_,afterL,afterR,perm,subL,subR⟩ := ProducerEventDiamond.machine_join_sublists formed
    (ProducerScheduleCoverage.detailed ct .nil left) (ProducerScheduleCoverage.detailed ct .nil right)
  obtain ⟨fs,r',a,sameL,rfl⟩ := ProducerEventReflection.reflect ct left.steps afterL
  obtain ⟨gs,u',b,sameR,rfl⟩ := ProducerEventReflection.reflect ct right.steps afterR
  exact ⟨fs,gs,r',u',a,b,sameL.trans sameR.symm,by
    simpa only [← events_append left,← events_append right] using perm,subL,subR⟩

/-- Project each detailed fan event to its two producer trees. A missing
    producer stays in the multiset as a missing key. The endpoint equality
    and length bounds hold even when no terminal graph is reachable. -/
theorem join (ct : t.Closed)
    (left : Trace (RefFire compareRequests) xs (refInit A t) r)
    (right : Trace (RefFire compareRequests) ys (refInit A t) u) :
    ∃ fs gs r' u', Trace (RefFire compareRequests) fs r r' ∧ Trace (RefFire compareRequests) gs u u' ∧
      graphOf (ProducerHistoryMachine.decode r') = graphOf (ProducerHistoryMachine.decode u') ∧
      ((contacts [] (xs ++ fs)).map name).Perm ((contacts [] (ys ++ gs)).map name) ∧
      fs.length ≤ ys.length ∧ gs.length ≤ xs.length := by
  obtain ⟨fs,gs,r',u',a,b,same,perm,subL,subR⟩ := detailed ct left right
  refine ⟨fs,gs,r',u',a,b,same,?_,?_,?_⟩
  · exact (ProducerScheduleCoverage.project_trace (left.append a)) ▸
      (ProducerScheduleCoverage.project_trace (right.append b)) ▸ (perm.filterMap project)
  · simpa only [events_length] using subL.length_le
  · simpa only [events_length] using subR.length_le

end S8S10.PortOrigin.NativeProducerJoin
