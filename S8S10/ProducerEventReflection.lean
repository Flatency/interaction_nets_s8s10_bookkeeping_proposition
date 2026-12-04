import S8S10.ProducerScheduleCoverage

namespace S8S10.PortOrigin.ProducerEventReflection

open ProducerHistoryMachine (Record machine labels)
open ProducerEventDiamond (Edge)
open ProducerScheduleCoverage (events)
open Schedule (Steps Trace)
open FrontCopyFanHistory (compareRequests)

/-- Reconstruct the native step at the principals selected by the detailed
    quotient edge. Their two resident producer labels determine the event
    even if another enabled pair would incur exactly the same charge. -/
theorem reflect_step (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r)
    (edge : Edge machine (graphOf (ProducerHistoryMachine.decode r)) e h) :
    ∃ f u, RefFire compareRequests r f u ∧ graphOf (ProducerHistoryMachine.decode u) = h ∧
      events r.past [f] = [e] := by
  have wf : (ProducerHistoryMachine.decode r).WellFormed (cellSignature Record Empty) [.neg] := by
    change (ProducerHistoryMachine.decorate r.net _).wellFormedB _ _ = true
    rw [ProducerHistoryMachine.decorate_wf]
    exact reference_compiled_wellFormed ct pre
  obtain ⟨p,n,c⟩ := e
  obtain ⟨i,j,patch,live,hit,paid,target⟩ := ProducerEventDiamond.lift (.of_wellFormed wf) edge
  cases p with
  | manager _ m => exact nomatch m
  | core a p =>
    cases n with
    | manager _ m => exact nomatch m
    | core b n =>
      obtain ⟨pa,rfl⟩ := ProducerHistoryMachine.resident_iff.mp live.2.1
      obtain ⟨nb,rfl⟩ := ProducerHistoryMachine.resident_iff.mp live.2.2.1
      have active : ActiveAt nativeSignature r.net i j a b := ⟨live.1,pa,nb,live.2.2.2⟩
      obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp
        (nativeRhs_total a b active.2.2.2.1 active.2.2.2.2.1 (compareRequests r i j))
      have fire := RefFire.fire (oracle := compareRequests) active rule
      obtain ⟨q,_,chosen,commit,after_⟩ := ProducerHistoryMachine.occurrence ct pre fire
      obtain rfl : q = patch := Option.some.inj (chosen.symm.trans hit)
      refine ⟨_,_,fire,?_,?_⟩
      · exact (congrArg graphOf after_).trans target
      · change c = _ at paid
        simp only [events,paid,commit,noManagers,GroupedReferenceProjection.charge,frameOf,labels]
        rfl

/-- Reflect a finite detailed physical schedule into native frames. The
    ordered event list includes both parents and the full charge at each
    step; the endpoint retains the producer-labelled quotient graph. -/
theorem reflect (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (tr : Trace (Edge machine) es (graphOf (ProducerHistoryMachine.decode r)) target) :
    ∃ fs u, Trace (RefFire compareRequests) fs r u ∧ graphOf (ProducerHistoryMachine.decode u) = target ∧
      events r.past fs = es := by
  generalize base : graphOf (ProducerHistoryMachine.decode r) = g at tr
  induction tr generalizing r k with
  | nil => exact ⟨[],r,.nil,base,rfl⟩
  | cons edge _ ih =>
    obtain ⟨f,s,fire,atNext,one⟩ := reflect_step ct pre (base ▸ edge)
    obtain ⟨fs,u,tail,atEnd,rest⟩ := ih (pre.snoc ⟨f,fire⟩) atNext
    have past : s.past = f :: r.past := by cases fire; rfl
    exact ⟨f :: fs,u,.cons fire tail,atEnd,by
      rw [events,← past,rest,(List.cons.inj one).1]⟩

end S8S10.PortOrigin.ProducerEventReflection
