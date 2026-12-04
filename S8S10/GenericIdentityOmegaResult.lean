import S8S10.GenericIdentityOmegaCoverage
import S8S10.ErasedOmegaPlacements
import S8S10.SourceReadTotality

namespace S8S10.PortOrigin.GenericIdentityOmegaResult

open GenericIdentityOmegaExample (source placement closed script record wire)
open FiniteSourceHistory (initial run firstEvent)
open FrontCopyFanHistory (compareRequests)
open FrontCopyMachine (implementation)
open Schedule (Steps Trace Terminal MaximalRun)
open ErasedOmegaPlacements (tally Counts)
open PublicPrefixReplay (Observers)

def value : Term := .lam ReferenceExamples.idTerm
def suffix : List Source.Addr := [[.fn],[.fn],[],[.body]]
def normalization (rightFirst : Bool) := script rightFirst ++ suffix

/-- Either order of the two inner redexes gives the same marked endpoint.
    The continuation erases Ω and finishes the two remaining identity calls. -/
theorem source_result : ∃ u, (∀ order, run (initial source) (normalization order) = some u) ∧
    u.erase = value ∧ value.normal = true := by
  refine ⟨(run (initial source) (normalization false)).get (by decide),?_,rfl,rfl⟩
  intro order
  cases order <;> decide

theorem normalizes : source.NormalFormOf value := by
  obtain ⟨u,both,eq,norm⟩ := source_result
  have beta := (FiniteSourceHistory.reach_of_run (both false)).erase
  exact ⟨by simpa only [FiniteSourceHistory.initial_erase,eq] using beta,norm⟩

/-- The source script ending at the normal form still witnesses all four
    cells for each of the two native copied-identity contacts. -/
theorem saved (order right i j : Bool) :
    firstEvent (record right i j) (initial source) (normalization order) =
      some (some (if i = j then [wire right i] else [])) := by
  obtain ⟨v,both,_,_⟩ := source_result
  obtain ⟨u,l,r⟩ := GenericIdentityOmegaExample.same_marked_reduct
  have pre : run (initial source) (script order) = some u := by cases order <;> assumption
  have rest : run u suffix = some v := by simpa [normalization,FiniteSourceHistory.run_append,pre] using both order
  exact FiniteSourceHistory.firstEvent_kept pre rest (GenericIdentityOmegaExample.joint order right i j)

def counts : Counts := ⟨40,5,1,7⟩
abbrev seed := refInit placement source
abbrev startNet := start implementation placement source closed
private abbrev sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem observed : (ReferenceDriver.finish? compareRequests 40 seed).map (fun r =>
    (tally (r.past.map Frame.action),Readback.graphRoot? (graphOf r.net))) = some (counts,some value) := by
  decide +kernel

/-- The terminal net itself reads the closed term λz.I at its root. -/
theorem driver : ∃ r, ReferenceDriver.finish? compareRequests 40 seed = some r ∧
    tally (r.past.map Frame.action) = counts ∧ ReadsRoot r.net value := by
  obtain ⟨r,done_,pair⟩ := Option.map_eq_some_iff.mp observed
  obtain ⟨paid,root⟩ := Prod.mk.inj pair
  exact ⟨r,done_,paid,(Readback.graphRoot_spec _ _).mpr root⟩

private theorem history (tr : Trace (RefFire compareRequests) fs seed r) :
    tally (r.past.map Frame.action) = tally (fs.map Frame.action) := by
  simp only [FixedReference.past_of_trace tr,seed,refInit,List.append_nil,List.map_reverse,tally,
    List.length_reverse,List.countP_reverse]

private theorem physical_witness : ∃ cs h, Trace (LiveFire implementation) cs startNet h ∧
    Terminal (RunStep implementation) h ∧ tally (cs.filterMap Charge.commit) = counts ∧
    ∀ w, AmbientCopySpec.physical h.val w ↔ source.NormalFormOf w := by
  obtain ⟨r,done_,count,root⟩ := driver
  obtain ⟨⟨_,_,path⟩,halt⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,tr,_⟩ := path.labels
  obtain ⟨cs,h,actual,paid,rel⟩ := sim.replayTrace tr (sim.initial placement source closed)
  have stop := sim.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel halt
  refine ⟨cs,h,actual,stop,by rw [paid,← history tr,count],fun w => ?_⟩
  rw [sim.observe rel stop w,AmbientCopySpec.of_ordinary root]
  exact ⟨fun eq => eq ▸ normalizes,normalizes.unique⟩

/-- On every completed physical schedule the retained-record read agrees
    exactly with the source normal form. The forty charges include all five
    ANN, the COMM, and the seven native beta interactions. -/
theorem physical_complete (tr : Trace (LiveFire implementation) cs startNet h)
    (halt : Terminal (RunStep implementation) h) :
    tally (cs.filterMap Charge.commit) = counts ∧ cs.length = 40 ∧ Cost.work 0 cs = 40 ∧
      ∀ w, AmbientCopySpec.physical h.val w ↔ source.NormalFormOf w := by
  obtain ⟨ds,g,known,stop,tallied,reads⟩ := physical_witness
  obtain ⟨rfl,perm⟩ := Schedule.LabelDiamond.agrees (PhysicalSquare.labelDiamond implementation) known tr stop halt
  have p := perm.filterMap Charge.commit
  have actual : tally (cs.filterMap Charge.commit) = counts := by
    rw [← tallied]
    simp only [tally,p.length_eq,p.countP_eq]
  have len := congrArg Counts.steps actual
  change (cs.filterMap Charge.commit).length = 40 at len
  rw [Refinement.visible_length (B := implementation) (fun e => FrontCopyMachine.commit_visible e) tr] at len
  have raw {x y : Live implementation} {as : List Charge} (path : Trace (LiveFire implementation) as x y) :
      Trace (Fire implementation.toMachine) as x.val y.val := by
    induction path with
    | nil => exact .nil
    | cons e _ ih => exact .cons e ih
  have work := zeroManager_trace_cost (implementation.initial placement source) (raw tr)
  exact ⟨actual,len,by simpa only [noManagers] using work.trans len,reads⟩

theorem physical_maximal (schedule : MaximalRun (RunStep implementation) startNet out) :
    ∃ h, out = some (40,h) ∧ (∀ {cs}, Trace (LiveFire implementation) cs startNet h →
      tally (cs.filterMap Charge.commit) = counts ∧ Cost.work 0 cs = 40) ∧
      ∀ w, AmbientCopySpec.physical h.val w ↔ source.NormalFormOf w := by
  obtain ⟨cs,h,path,halt,_,_⟩ := physical_witness
  obtain ⟨_,len,_,reads⟩ := physical_complete path halt
  refine ⟨h,len ▸ PhysicalSquare.maximal path.steps halt schedule,?_,reads⟩
  intro ds other
  obtain ⟨c,_,work,_⟩ := physical_complete other halt
  exact ⟨c,work⟩

theorem native_complete (path : Steps (RefStep compareRequests) k seed r) (halt : Terminal (RefStep compareRequests) r) :
    k = 40 ∧ tally (r.past.map Frame.action) = counts ∧
      ∀ w, AmbientCopySpec.reference.denotes r w ↔ source.NormalFormOf w := by
  obtain ⟨fs,tr,len⟩ := path.labels
  obtain ⟨cs,h,actual,paid,rel⟩ := sim.replayTrace tr (sim.initial placement source closed)
  have stop := sim.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel halt
  obtain ⟨tallied,_,_,reads⟩ := physical_complete actual stop
  rw [paid] at tallied
  have num := congrArg Counts.steps tallied
  change (fs.map Frame.action).length = 40 at num
  exact ⟨by simpa [len] using num,(history tr).trans tallied,fun w => (sim.observe rel stop w).symm.trans (reads w)⟩

abbrev lookup := SingleIdentityScheduleAudit.lookup 1

private theorem at_fan : NativeCoverageTree.Covered lookup compareRequests seed :=
  GenericIdentityOmegaCoverage.covered

/-- Each source reader searches one step to the pre-state of its observed
    beta. The public audit therefore needs zero additional search depth. -/
theorem audit (v : Observers) : FinitePublicCoverage.audit lookup v 0 40 placement source = true := by
  obtain ⟨r,done_,_⟩ := driver
  rw [FinitePublicCoverage.audit_eq closed,NativeCoverageTree.check_iff]
  refine ⟨fun pre => (NativeDriverBound.finish_iff_bound closed placement 40).mp (by simp [done_]) _ _ pre,?_⟩
  intro k s p n pre live
  rw [SourcePrefixReplay.bounded,SourceWindowExtension.base,at_fan pre live]
  rfl

/-- The very same script both saves the two copy tables and normalizes the
    source. Its endpoint is compared with the actual read from the terminal
    net after all native branches have been covered. -/
theorem certificate (v : Observers) (order : Bool) :
    AmbientResultCertificate.certify lookup v 0 40 0 (normalization order) placement source = some value := by
  obtain ⟨r,done_,_,root⟩ := driver
  obtain ⟨⟨_,_,path⟩,halt⟩ := ReferenceDriver.sound done_
  have read : AmbientResultCertificate.readAt r 0 = some value := by
    simp [AmbientResultCertificate.readAt,(Readback.graphRoot_spec (graphOf r.net) value).mp root]
  obtain ⟨u,legal,er,norm⟩ := source_result
  have check := AmbientResultCertificate.verify_of_read closed path halt read (legal order) er norm
  simp [AmbientResultCertificate.certify,audit v,done_,check,guard]

theorem public_maximal (v : Observers) (rem : Paired)
    (schedule : MaximalRun (RefStep (SourceWindowExtension.reference lookup v rem)) seed out) :
    ∃ r, out = some (40,r) ∧ tally (r.past.map Frame.action) = counts ∧
      ∀ w, AmbientCopySpec.reference.denotes r w ↔ source.NormalFormOf w := by
  have cover : SourceWindowExtension.Covers lookup v placement source :=
    (FinitePublicCoverage.audit_sound (SingleIdentityScheduleAudit.sound 1) closed (audit v)).2
  have equivalent := fun {j s} => FinitePublicCoverage.steps_iff (k := j) (r := s)
    (SingleIdentityScheduleAudit.sound 1) closed cover rem
  cases schedule with
  | finite path stop =>
    obtain ⟨len,actions,reads⟩ := native_complete (equivalent.mpr path)
      ((ref_terminal_iff compareRequests _).mpr ((ref_terminal_iff _ _).mp stop))
    exact ⟨_,by rw [len],actions,reads⟩
  | infinite forever =>
    obtain ⟨r,done_,_⟩ := driver
    obtain ⟨_,long⟩ := forever.prefixOfLength 41
    have bound := (NativeDriverBound.finish_iff_bound closed placement 40).mp (by simp [done_]) _ _ (equivalent.mpr long)
    omega

/-- Source coverage holds on states reached by the table rules themselves. -/
theorem source_total : SourceReadTotality.Total placement source :=
  (SourceReadTotality.pointwise_iff closed).mpr (fun pre live =>
    ⟨1,GenericIdentityOmegaCoverage.covered pre live⟩)

/-- The strict source machine (with no oracle default) delivers the same
    normal form and interaction counts for every maximal execution. -/
theorem source_maximal (schedule : MaximalRun (SourceReadJoin.Step source) seed out) :
    ∃ r, out = some (40,r) ∧ tally (r.past.map Frame.action) = counts ∧
      ∀ w, AmbientCopySpec.reference.denotes r w ↔ source.NormalFormOf w := by
  cases (SourceReadTotality.maximal_iff closed source_total).mp schedule with
  | finite path stopped =>
    obtain ⟨len,actions,reads⟩ := native_complete path stopped
    exact ⟨_,by rw [len],actions,reads⟩
  | infinite run =>
    obtain ⟨r,done_,_⟩ := driver
    obtain ⟨_,long⟩ := run.prefixOfLength 41
    have bound := (NativeDriverBound.finish_iff_bound closed placement 40).mp (by simp [done_]) _ _ long
    omega

end S8S10.PortOrigin.GenericIdentityOmegaResult
