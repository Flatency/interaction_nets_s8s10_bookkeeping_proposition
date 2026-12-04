import S8S10.ProducerPolicySchedules
import S8S10.NativeProducerJoin

namespace S8S10.PortOrigin.KeyedProducerJoin

open Schedule (Steps Trace)
open ProducerPolicySchedules (Policy oracle machine)
open ProducerHistoryMachine (Record Node decode labels decorate newborn)
open ProducerScheduleCoverage (events)
open ProducerEventDiamond (Edge)

private theorem reflect_step {choose : Policy} (wf : r.net.WellFormed nativeSignature [.neg])
    (edge : Edge (machine choose) (graphOf (ProducerHistoryMachine.decode r)) e h) :
    ∃ f u, RefFire (oracle choose) r f u ∧ graphOf (ProducerHistoryMachine.decode u) = h ∧ events r.past [f] = [e] := by
  have formed : (ProducerHistoryMachine.decode r).WellFormed (cellSignature Record Empty) [.neg] := by
    change (decorate r.net _).wellFormedB _ _ = true
    rwa [ProducerHistoryMachine.decorate_wf]
  obtain ⟨p,n,c⟩ := e
  obtain ⟨i,j,patch,live,hit,paid,target⟩ := ProducerEventDiamond.lift (.of_wellFormed formed) edge
  cases p with
  | manager _ m => exact nomatch m
  | core a p =>
    cases n with
    | manager _ m => exact nomatch m
    | core b n =>
      obtain ⟨pa,rfl⟩ := ProducerHistoryMachine.resident_iff.mp live.2.1
      obtain ⟨nb,rfl⟩ := ProducerHistoryMachine.resident_iff.mp live.2.2.1
      let p := labels r i a
      let n := labels r j b
      let f := frameOf (oracle choose) r i j a b
      let d := if a = .dupPos ∧ b = .dupNeg then choose p.2 n.2 else false
      have norm : d = f.action.pairing.getD false := by
        by_cases both : a = .dupPos ∧ b = .dupNeg
        · obtain ⟨rfl,rfl⟩ := both; rfl
        · simp [d,f,frameOf,actionOf,both]
      have act : actionOf a b d = f.action := by
        rw [norm]
        by_cases both : a = .dupPos ∧ b = .dupNeg <;> simp [f,frameOf,actionOf,both]
      have active : ActiveAt nativeSignature r.net i j a b := ⟨live.1,pa,nb,live.2.2.2⟩
      obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp
        (nativeRhs_total a b active.2.2.2.1 active.2.2.2.2.1 (oracle choose r i j))
      have found : nativeRhs d a b = some rhs := (norm ▸ Lineage.actual_patch ..).trans rule
      change (nativeRhs d a b >>= fun rhs => some (⟨decorate rhs
        (fun slot _ => newborn a b p n rhs (actionOf a b d) slot),some (actionOf a b d)⟩ : Patch Record Empty)) = _ at hit
      rw [found,act] at hit
      cases Option.some.inj hit
      refine ⟨_,_,RefFire.fire active rule,?_,?_⟩
      · exact (congrArg graphOf (ProducerHistoryMachine.decode_successor active rule)).trans target
      · change c = ⟨some f.action,managerCount (decorate rhs _)⟩ at paid
        simp only [events,paid,noManagers,GroupedReferenceProjection.charge,frameOf,labels]
        rfl

theorem reflect {choose : Policy} (wf : r.net.WellFormed nativeSignature [.neg])
    (tr : Trace (Edge (machine choose)) es (graphOf (ProducerHistoryMachine.decode r)) target) :
    ∃ fs u, Trace (RefFire (oracle choose)) fs r u ∧ graphOf (ProducerHistoryMachine.decode u) = target ∧ events r.past fs = es := by
  generalize base : graphOf (ProducerHistoryMachine.decode r) = g at tr
  induction tr generalizing r with
  | nil => exact ⟨[],r,.nil,base,rfl⟩
  | cons edge _ ih =>
    obtain ⟨f,s,fire,atNext,one⟩ := reflect_step wf (base ▸ edge)
    obtain ⟨fs,u,tail,atEnd,rest⟩ := ih (fire.wellFormed wf) atNext
    have past : s.past = f :: r.past := by cases fire; rfl
    exact ⟨f :: fs,u,.cons fire tail,atEnd,by rw [events,← past,rest,(List.cons.inj one).1]⟩

/-- The two tails retain the opposing prefix's ordered parent records, output histories and charges. -/
theorem join {choose : Policy} (wf : s.net.WellFormed nativeSignature [.neg])
    (left : Trace (RefFire (oracle choose)) xs s r) (right : Trace (RefFire (oracle choose)) ys s u) :
    ∃ fs gs v w, Trace (RefFire (oracle choose)) fs r v ∧ Trace (RefFire (oracle choose)) gs u w ∧
      graphOf (ProducerHistoryMachine.decode v) = graphOf (ProducerHistoryMachine.decode w) ∧
      (events s.past (xs ++ fs)).Perm (events s.past (ys ++ gs)) ∧
      (events r.past fs).Sublist (events s.past ys) ∧ (events u.past gs).Sublist (events s.past xs) := by
  have good : ProducerEventDiamond.Formed [.neg] (graphOf (ProducerHistoryMachine.decode s)) := by
    refine ⟨_,rfl,?_⟩
    change (decorate s.net _).wellFormedB _ _ = true
    rw [ProducerHistoryMachine.decorate_wf]
    exact wf
  obtain ⟨_,_,_,l,h,perm,subL,subR⟩ := ProducerEventDiamond.machine_join_sublists good
    (ProducerPolicySchedules.detailed left) (ProducerPolicySchedules.detailed right)
  obtain ⟨fs,v,a,eq,rfl⟩ := reflect (reference_wellFormed left.steps wf) l
  obtain ⟨gs,w,b,eq',rfl⟩ := reflect (reference_wellFormed right.steps wf) h
  exact ⟨fs,gs,v,w,a,b,eq.trans eq'.symm,by
    simpa only [NativeProducerJoin.events_append left,NativeProducerJoin.events_append right] using perm,subL,subR⟩

end S8S10.PortOrigin.KeyedProducerJoin
