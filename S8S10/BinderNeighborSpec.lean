import S8S10.BinderNeighborFour
import S8S10.LocalTerminalDriver

namespace S8S10.PortOrigin.BinderNeighborSpec

open BinderNeighborRead (atFuel observes prepare)
open LastSplitDecision (policy)

/-- All runtime inputs are physical. The unshared read has priority;
    the inspection depth bounds shared traversal. -/
def readAt (g : Graph (LocalFanPatch.Node LastSplitDecision.Request)) (d : Nat) : Option Term :=
  Readback.graphRoot? (Graph.mapLabels GroupedRequestMachine.eraseTag (prepare g)) <|> atFuel g d

theorem read_iff : observes g v ↔ ∃ d, readAt g d = some v := by
  change RetainedRoot.atRoot _ (AmbientCopyObservation.observation (prepare g)) v ↔ _
  cases h : Readback.graphRoot? (Graph.mapLabels GroupedRequestMachine.eraseTag (prepare g)) with
  | none => simp [RetainedRoot.atRoot,readAt,h,AmbientCopyObservation.observation,atFuel]
  | some w => simp [RetainedRoot.atRoot,readAt,h]

/-- Compare the physical result with an independently checked reference
    read and a marked source beta development. The depths may differ. -/
def verify (r : RefState) (sourceSteps : List Source.Addr) (referenceDepth physicalDepth : Nat) : Option Term := do
  let v ← AmbientResultCertificate.verify r referenceDepth sourceSteps
  let w ← readAt (graphOf (LocalFanPatch.decode policy r)) physicalDepth
  guard (v == w)
  return w

theorem verify_iff : verify r xs a b = some v ↔ AmbientResultCertificate.verify r a xs = some v ∧
    readAt (graphOf (LocalFanPatch.decode policy r)) b = some v := by
  cases x : AmbientResultCertificate.verify r a xs <;>
    cases y : readAt (graphOf (LocalFanPatch.decode policy r)) b <;> simp [verify,x,y,guard,failure]
  next ref result =>
    by_cases eq : ref = result <;> simp_all
    exact fun h j => eq (h.trans j.symm)

/-- For a particular input the checked physical decisions on this halt
    suffice; global exactness is not needed to certify its other schedules. -/
theorem maximal_of_verify (ct : t.Closed)
    (driver : ReferenceDriver.finish? FrontCopyFanHistory.compareRequests budget (refInit A t) = some r)
    (paid : SourcePrefixReplay.accepts (fun s p n => some (LocalFanPatch.oracle policy s p n)) [] r.past.reverse = true)
    (result : verify r xs a b = some v) (run : Schedule.MaximalRun (RunStep (LocalFanPatch.implementation policy))
      (start _ A t ct) out) :
    ∃ h, out = some (r.past.length,h) ∧ t.NormalFormOf v ∧
      (∀ w, observes h.val w ↔ t.NormalFormOf w) ∧
      ∀ {cs}, Schedule.Trace (LiveFire (LocalFanPatch.implementation policy)) cs (start _ A t ct) h →
        Cost.work 0 cs = r.past.length := by
  have path := LocalTerminalDriver.frames driver
  obtain ⟨ref,physical⟩ := verify_iff.mp result
  obtain ⟨halt,_,nf⟩ := (AmbientResultCertificate.exists_verify_iff ct path.steps).mp ⟨a,xs,ref⟩
  have compact := (SourcePrefixReplay.accepts_iff path).mp paid (LocalFanPatch.oracle policy)
  obtain ⟨h,done_,rep,work⟩ := LocalFanPatch.maximal policy ct compact
    ((ref_terminal_iff _ _).mpr ((ref_terminal_iff _ _).mp halt)) run
  have seen : observes h.val v := rep ▸ read_iff.mpr ⟨b,physical⟩
  refine ⟨h,by simpa only [List.length_reverse] using done_,nf,fun w => ?_,
    fun tr => by simpa only [noManagers,List.length_reverse] using work tr⟩
  exact ⟨fun h => AmbientCopySpec.unique seen h ▸ nf,fun hw => nf.unique hw ▸ seen⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem duplicated_four :
    verify StackReadbackLimit.endState SharedResultCertificate.betaSteps 18 18 =
      some FrontCopySoundnessTest.normalForm := by decide +kernel

/-- Public terminal correctness and the chosen work bound reduce to
    finite certificates on the deterministic driver, under exact local
    pairing. Frozen termination remains a separate source obligation. -/
theorem meets_iff (ok : SourceTableSemantics.Compatible S) (exact : LocalFanPatch.Decisions policy S)
    (fallback : Oracle) :
    MeetsSpec (SourceTableReference.paired S) (SourcePrefixReplay.completeWith (SourceTableReference.answer S) fallback)
      (LocalFanPatch.implementation policy) (LocalFanPatch.interpretation policy) observes F AmbientCopySpec.reference ↔
      (∀ {A t budget r}, t.Closed → ReferenceDriver.finish? FrontCopyFanHistory.compareRequests budget (refInit A t) = some r →
        (∃ xs a b v, verify r xs a b = some v) ∧ r.past.length ≤ F (compileRoot A t).nodes.length r.past.length) ∧
      LocalTerminalDriver.FrozenHalts := by
  rw [LocalTerminalDriver.meets_iff (observe := observes) ok exact fallback (fun left right => AmbientCopySpec.unique left right)]
  apply and_congr_left'
  constructor
  · intro checked A t budget r ct found
    obtain ⟨⟨a,xs,v,ref,seen⟩,fee⟩ := checked ct found
    obtain ⟨b,phys⟩ := read_iff.mp seen
    exact ⟨⟨xs,a,b,v,verify_iff.mpr ⟨ref,phys⟩⟩,fee⟩
  · intro checked A t budget r ct found
    obtain ⟨⟨xs,a,b,v,test⟩,fee⟩ := checked ct found
    have both := verify_iff.mp test
    exact ⟨⟨a,xs,v,both.1,read_iff.mpr ⟨b,both.2⟩⟩,fee⟩

end S8S10.PortOrigin.BinderNeighborSpec
