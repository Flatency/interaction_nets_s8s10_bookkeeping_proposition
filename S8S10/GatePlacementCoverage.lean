import S8S10.GatePlacementRepresentatives

namespace S8S10.PortOrigin.GatePlacementCoverage

open ProducerScheduleCoverage (Event events project)
open ProducerBindingTransport (Key key)
open ProducerHistoryMachine (Record labels machine)
open Schedule (Trace Terminal Steps MaximalRun Unlabelled)
open FrontCopyFanHistory (compareRequests)
open TraceSourceJoin (contacts)
open GroupedResidualCertificate (entry)
open GroupedSelfLive (src nf closed)
open SourceReportSchedules (Reports Selects reader)
open SourceTableSemantics (Fires)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Keep the committed pairing with its two producer trees. Unnamed fans
    remain visible as entries whose first component is none. -/
def signed (e : Event) : Option (Option Key × Bool) := do
  let k ← project e
  return (k,(e.charge.commit.bind (·.pairing)).getD false)

theorem signed_trace (tr : Trace (RefFire o) fs r u) :
    (events r.past fs).filterMap signed = (contacts r.past fs).map entry := by
  induction tr with
  | nil => rfl
  | @cons r f s fs u edge _ ih =>
    have past : s.past = f :: r.past := by cases edge; rfl
    cases edge with
    | @fire i j a b rhs active selected =>
      by_cases fan : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := fan
        simpa [events,contacts,← past,frameOf,actionOf,signed,project,entry,key,labels,GroupedReferenceProjection.charge] using
          ih
      · have noFan (p n : Record) (charge : Charge) :
            signed ⟨.core a p,.core b n,charge⟩ = none := by
          have h : project ⟨.core a p,.core b n,charge⟩ = none := by
            unfold project
            split <;> simp_all
          simp [signed,h]
        simpa [events,contacts,← past,frameOf,actionOf,fan,noFan] using ih

/-- A terminal schedule bounds the multiplicity of each producer pair
    together with its actual bit on every other prefix. -/
theorem prefix_entries (ct : t.Closed) (full : Trace (RefFire compareRequests) fs (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z)
    (pre : Trace (RefFire compareRequests) ps (refInit A t) r) :
    ∃ rest, ((contacts [] fs).map entry).Perm ((contacts [] ps).map entry ++ rest) := by
  have formed : ProducerEventDiamond.Formed [.neg] (graphOf (ProducerHistoryMachine.decode (refInit A t))) :=
    ⟨_,rfl,ProducerHistoryMachine.implementation.initialWF A t ct⟩
  obtain ⟨tail,_,perm⟩ := ProducerEventDiamond.machine_prefix formed (ProducerScheduleCoverage.detailed ct .nil full)
    (ProducerHistoryMachine.terminal ct full.steps halt) (ProducerScheduleCoverage.detailed ct .nil pre)
  exact ⟨tail.filterMap signed,by simpa only [List.filterMap_append,signed_trace full,signed_trace pre] using perm.filterMap signed⟩

theorem complete_entries (ct : t.Closed) (full : Trace (RefFire compareRequests) fs (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z)
    (other : Trace (RefFire compareRequests) ps (refInit A t) r) (end_ : Terminal (RefStep compareRequests) r) :
    ((contacts [] fs).map entry).Perm ((contacts [] ps).map entry) := by
  have formed : ProducerEventDiamond.Formed [.neg] (graphOf (ProducerHistoryMachine.decode (refInit A t))) :=
    ⟨_,rfl,ProducerHistoryMachine.implementation.initialWF A t ct⟩
  have perm := (ProducerEventDiamond.machine_completed formed (ProducerScheduleCoverage.detailed ct .nil full)
    (ProducerScheduleCoverage.detailed ct .nil other) (ProducerHistoryMachine.terminal ct full.steps halt)
    (ProducerHistoryMachine.terminal ct other.steps end_)).2
  simpa only [signed_trace full,signed_trace other] using perm.filterMap signed

private theorem finite_audit : (AffinePlacements.markings src).all (fun m => GatePlacementAudit.check (AffinePlacements.place m)) = true :=
  GatePlacementAudit.from_classes (fun ⟨a,b,d⟩ => by
    cases a <;> cases b <;> cases d
    · exact GatePlacementAudit.checked000
    · exact GatePlacementAudit.checked001
    · exact GatePlacementAudit.checked010
    · exact GatePlacementAudit.checked011
    · exact GatePlacementAudit.checked100
    · exact GatePlacementAudit.checked101
    · exact GatePlacementAudit.checked110
    · exact GatePlacementAudit.checked111)

theorem witness (A : Placement) :
    ∃ z, finish A = some z ∧ Trace (RefFire compareRequests) z.past.reverse (refInit A src) z ∧
      Terminal (RefStep compareRequests) z ∧ z.past.length = cost A ∧
      Readback.graphRoot? (graphOf z.net) = some nf ∧ (entries z).Perm (table (core A)) := by
  let m := (AffinePlacements.appPaths [] src).filter A
  obtain ⟨mem,same⟩ := AffinePlacements.filtered_marking src A
  have at_ (p) (h : p ∈ AffinePlacements.appPaths [] src) : AffinePlacements.place m p = A p := by
    simp [m,AffinePlacements.place,h]
  have k0 := at_ [] (by decide +kernel)
  have k1 := at_ [.fn,.body,.body] (by decide +kernel)
  have k2 := at_ [.fn,.body,.body,.fn] (by decide +kernel)
  have k3 := at_ GateOperandPlacements.argumentBody (by decide +kernel)
  have k4 := at_ [.arg,.body] (by decide +kernel)
  have k5 := at_ BodyPlacementGap.gate (by decide +kernel)
  have ce : core (AffinePlacements.place m) = core A := by simp [core,k3,k4,k5]
  have co : cost (AffinePlacements.place m) = cost A := by simp [cost,ce,outer,List.countP_cons,k0,k1,k2]
  have eq : finish (AffinePlacements.place m) = finish A :=
    congrArg (fun g => ReferenceDriver.finish? compareRequests 61 (RefState.mk g [])) same
  have h := List.all_eq_true.mp finite_audit m mem
  simp only [GatePlacementAudit.check,eq,ce,co] at h
  obtain ⟨z,found,ok⟩ := (Option.any_eq_true ..).mp h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨_,_,pre⟩,stop⟩ := ReferenceDriver.sound found
  obtain ⟨fs,path,_⟩ := pre.labels
  have hist : z.past.reverse = fs := by simp [FixedReference.past_of_trace path,refInit]
  exact ⟨z,found,hist.symm ▸ path,stop,ok.1.1,ok.1.2,ok.2⟩

end S8S10.PortOrigin.GatePlacementCoverage



