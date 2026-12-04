import S8S10.LastSplitDecision
import S8S10.CopiedForkLastBranchCollision
import S8S10.RepeatedNextLexicalRead

namespace S8S10.PortOrigin.LastSplitExamples

open LastSplitDecision (policy)
open GroupedReferenceProjection (charge)
open Schedule (Trace)
open ExtendedSourceMachine (Read Fires)
open RepeatedTrace (initial placement)
open RepeatedSource (source)
open RepeatedCoverageFrontier (closed)
open RepeatedAllScheduleContacts (frames endpoint)
open RepeatedNextPhysicalInterval (Phys locate)
open RepeatedNextLexicalRead (Layout cells)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Audit the local rule against source-justified firings. The finite halt
    certificate is for this compiled net; exactness quantifies over all its schedules. -/
theorem repeated_exact : SourceDecisionView.Exact Read (fun A t => A = placement ∧ t = source)
    (LocalFanPatch.view policy) (LocalFanPatch.decision policy) := by
  apply LocalFanPatch.exact_of_halt policy ExtendedSourceMachine.compatible closed
    (RepeatedPinRead.pool .nil RepeatedAllScheduleContacts.full).1
    ((ReferenceCertificate.stopped_iff _ _).mpr RepeatedAllScheduleContacts.halted)
  decide +kernel

private theorem physical (path : Trace (Fires source) fs initial z) :
    Trace (Fire (LocalFanPatch.machine policy)) (fs.map charge)
      (graphOf ((LocalFanPatch.implementation policy).initial placement source))
      (graphOf (LocalFanPatch.decode policy z)) := by
  rw [← LocalFanPatch.init_eq policy closed]
  exact LocalFanPatch.native_trace policy ((SourceDecisionView.exact_iff_traces.mp repeated_exact
    ⟨rfl,rfl⟩ _ _).mpr path)

/-- At the first fan firing after COMM the source snapshot gives a lexical
    test for all four slots. The local rule realizes the same prefix, including
    this ANN, and every continuation chosen from the FrontCopy successor. -/
theorem repeated_next (path : Trace Phys cs RepeatedNextPhysicalInterval.start target)
    (cut : locate cs = some (a,b)) :
    ∃ fs r f u h ys ports s,
      Trace (Fires source) fs initial r ∧ fs.map charge = a.before ++ a.event :: b.before ∧
      Fires source r f u ∧ charge f = b.event ∧ graphOf (FrontCopyReplay.decode u) = h ∧
      Trace Phys b.after_ h target ∧ Layout r f.positiveId f.negativeId ys ports ∧
      FiniteSourceHistory.run (FiniteSourceHistory.initial source) ys = some s ∧
      (∀ i j, Source.binderAt s.erase (ports i j).1 = some (ports i j).2 ↔ i = j) ∧
      BindingChoice.select (cells s ports) = some true ∧
      RepeatedNextPhysicalInterval.pairing b.event = some true ∧
      ∀ {ds g}, Trace Phys ds h g → ∃ hs z, ds = hs.map charge ∧
        (∀ fallback, Trace (RefFire (SourcePrefixReplay.completeWith (SourceTableReference.answer Read) fallback))
          (fs ++ f :: hs) initial z) ∧
        Trace (Fire (LocalFanPatch.machine policy)) ((fs ++ f :: hs).map charge)
          (graphOf ((LocalFanPatch.implementation policy).initial placement source))
          (graphOf (LocalFanPatch.decode policy z)) ∧ RepeatedNextPhysicalRead.Observes z g := by
  obtain ⟨_,h,fs,r,f,u,_,edges,ys,ports,s,_,_,post,prior,fees,_,edge,cost,there,
    _,layout,ran,table,_,bound,_,_,bit,tail⟩ := RepeatedNextLexicalRead.crossing path cut
  have diag := RepeatedEarlyMeetings.diagonal (q := cells s ports) (w := fun i _ => edges i)
    (fun i j => by simp [table,RepeatedNextOriginTable.rows,beq_iff_eq])
  have selected := (BindingChoice.select_eq_some_iff ..).mpr diag
  refine ⟨fs,r,f,u,h,ys,ports,s,prior,fees,edge,cost.symm,there,post,layout,ran,bound,
    selected,bit.symm.trans selected,?_⟩
  intro ds g actual
  obtain ⟨hs,z,rest,paid,_,obs⟩ := tail actual
  have tr := prior.append (.cons edge rest)
  exact ⟨hs,z,paid,(ExtendedSourceMachine.public_prefix closed).mp tr,physical tr,obs⟩

private theorem realize (ct : t.Closed) (run : Trace (RefFire o) fs (refInit A t) r)
    (ok : SourcePrefixReplay.accepts (fun v i j => some (LocalFanPatch.oracle policy v i j)) [] fs = true) :
    Trace (Fire (LocalFanPatch.machine policy)) (fs.map charge)
      (graphOf ((LocalFanPatch.implementation policy).initial A t)) (graphOf (LocalFanPatch.decode policy r)) := by
  rw [← LocalFanPatch.init_eq policy ct]
  exact LocalFanPatch.native_trace policy ((SourcePrefixReplay.accepts_iff run).mp ok (LocalFanPatch.oracle policy))

open LastCopyCollision (Meeting)
open ReplicaEagerFrontier (stop)

/-- The two formerly indistinguishable sites are reachable in the new
    machine, and the new rule actually takes their opposite source choices. -/
theorem repairs (m : Meeting) :
    let r := m.net
    let g := graphOf (LocalFanPatch.decode policy r)
    Trace (Fire (LocalFanPatch.machine policy)) (r.past.reverse.map charge)
      (graphOf ((LocalFanPatch.implementation policy).initial allLAPP LastCopyCollision.source)) g ∧
    (∃ h, Fire (LocalFanPatch.machine policy) g ⟨some (actionOf .dupPos .dupNeg m.ann),0⟩ h) ∧
    ∃ rows, SourceBindingAgreement.Read LastCopyCollision.source r m.p m.n [[]] rows ∧
      BindingChoice.select rows = some m.ann := by
  have ans : LocalFanPatch.oracle policy m.net m.p m.n = m.ann := by cases m <;> decide +kernel
  let mv : PortOrigin.Trace.Move := ⟨m.p,m.n,.dupPos,.dupNeg⟩
  have step := NativeCoverageTree.next_fire (o := LocalFanPatch.oracle policy) (m := mv)
    ((First.mem_moves ..).mpr (LastCopyCollision.live m))
  exact ⟨realize LastCopyCollision.closed (LastCopyCollision.reached _) (by cases m <;> decide +kernel),
    ⟨_,by simpa only [mv,charge,frameOf,ans] using LocalFanPatch.native_step policy step⟩,
    LastCopyCollision.window m⟩

attribute [local irreducible] ReplicaPublicExample.atStep

theorem copied_comm :
    let z := ReplicaPublicExample.atStep 21
    Trace (Fire (LocalFanPatch.machine policy)) (z.past.reverse.map charge)
      (graphOf ((LocalFanPatch.implementation policy).initial allLAPP GroupedOperandExample.source))
      (graphOf (LocalFanPatch.decode policy z)) ∧
    SourceTableReference.answer ReplicaCopiedForkWindow.WithCopied stop 40 36 = some false ∧
    (z.past.head?.bind (fun f => f.action.pairing)) = some false := by
  obtain ⟨f,tr,_,_,_⟩ := ReplicaCopiedForkWindow.twenty_one
  have native := ((SourceTableSemantics.explained_iff CopiedForkAgreement.union_compatible GroupedOperandExample.closed
    (.nil (s := refInit allLAPP GroupedOperandExample.source))).mp tr).1
  have past := FixedReference.past_of_trace native
  have eq : (ReplicaPublicExample.atStep 21).past.reverse = stop.past.reverse ++ [f] := by
    simpa only [refInit,List.append_nil,List.reverse_reverse] using congrArg List.reverse past
  rw [← eq] at native
  exact ⟨realize GroupedOperandExample.closed native (by decide +kernel),
    CopiedForkLastBranchCollision.physical_mismatch.2.2,by decide +kernel⟩

end S8S10.PortOrigin.LastSplitExamples
