import S8S10.BoundedTableCoverage
import S8S10.LastCopyPlacements
import S8S10.LastCopyEagerContact
import S8S10.LocalFanPatchExamples
import S8S10.LocalFanPatchSource

namespace S8S10.PortOrigin.LastBranchSourceCoverage

open LastCopyCollision (source closed)
open LastCopyPlacements (marking driver labels steps)
open LastCopyEagerContact (extended extendedSearch extended_compatible)
open LocalFanPatch (lastBranch)
open FrontCopyFanHistory (compareRequests)
open SourceTableSemantics (Fires)
open Schedule (Trace MaximalRun)
open ReferenceExamples (dupTerm)

private def oldSearch : SourceTableSearch.Search SourceBindingAgreement.Read :=
  ⟨SingleIdentityScheduleAudit.lookup,SourceReadMachine.bounded_iff⟩

private def branchLookup : SourcePrefixReplay.Lookup := fun r p n => some (LastBranchDecision.oracle r p n)

private def report (z : RefState) :=
  let fs := z.past.reverse
  (extendedSearch.check 0 fs, extendedSearch.check 1 fs, oldSearch.check 3 fs,
    SourcePrefixReplay.accepts branchLookup [] fs, Readback.graphRoot? (graphOf z.net))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem eight (o l r : Bool) :
    (ReferenceDriver.finish? compareRequests 31 (refInit (marking o l r) source)).map report =
      some (false,true,!r,true,some dupTerm) := by
  cases o <;> cases l <;> cases r <;> decide +kernel

private theorem checked (done_ : ReferenceDriver.finish? compareRequests 31 (refInit A source) = some z) :
    report z = (false,true,!A [.arg,.body],true,some dupTerm) := by
  have all := eight (A []) (A [.fn,.body]) (A [.arg,.body])
  rwa [LastCopyPlacements.marking_init,done_,Option.map_some,Option.some.injEq] at all

private theorem exhausted : FiniteSourceHistory.check (fun _ => true) 3 (FiniteSourceHistory.initial source) = true := by
  decide +kernel

theorem beta_bound (pre : Schedule.Steps Term.Beta n source u) : n ≤ 3 :=
  SourceExhaustion.check_iff_beta.mp exhausted (by simpa using pre)

/-- At all eight markings the extended reader covers every reachable pair
    with budget one. Zero fails at each marking. The previous reader has
    unbounded coverage exactly when the application inside D was frozen. -/
theorem coverage (A : Placement) :
    (∀ m, NativeCoverageTree.Covered (extendedSearch.lookup m) compareRequests (refInit A source) ↔ 1 ≤ m) ∧
    (SourceTableReference.Covered SourceBindingAgreement.Read A source ↔ A [.arg,.body] = false) := by
  obtain ⟨z,done_,_⟩ := driver A
  have path := labels done_
  have stop := (ReferenceDriver.sound done_).2
  obtain ⟨zero,one,old,_⟩ := (show _ ∧ _ ∧ _ ∧ _ from by simpa only [report,Prod.mk.injEq] using checked done_)
  have cover : NativeCoverageTree.Covered (extendedSearch.lookup 1) compareRequests (refInit A source) := by
    intro k r p n pre live
    exact (BoundedTableCoverage.check_iff extendedSearch extended_compatible closed path stop).mp one pre live
  refine ⟨fun m => ⟨?_,?_⟩,?_⟩
  · intro all
    cases m with
    | zero =>
      have hit := (BoundedTableCoverage.check_iff extendedSearch extended_compatible closed path stop).mpr all
      rw [zero] at hit; contradiction
    | succ => omega
  · intro le k r p n pre live
    obtain ⟨xs,rows,len,read,pick⟩ := (extendedSearch.exact_iff closed pre).mp (cover pre live)
    exact (extendedSearch.exact_iff closed pre).mpr ⟨xs,rows,Nat.le_trans len le,read,pick⟩
  · rw [BoundedTableCoverage.exhaustive_iff oldSearch SourceReadJoin.compatible closed
      (fun read => read.legal) exhausted path stop,old]
    cases A [.arg,.body] <;> decide

private theorem certified (done_ : ReferenceDriver.finish? compareRequests 31 (refInit A source) = some z) :
    Trace (Fires extended source) z.past.reverse (refInit A source) z ∧
    SourceDecisionView.Exact extended (fun B t => B = A ∧ t = source)
      (LocalFanPatch.view lastBranch) (LocalFanPatch.decision lastBranch) := by
  obtain ⟨_,one,_,localBit,_⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from by simpa only [report,Prod.mk.injEq] using checked done_)
  have strict := (extendedSearch.trace_iff extended_compatible closed (labels done_)).mpr ⟨1,one⟩
  refine ⟨strict,LocalFanPatch.exact_of_halt lastBranch extended_compatible closed strict
    ((ReferenceCertificate.stopped_iff ..).mpr (ReferenceDriver.sound done_).2) ?_⟩
  simpa only [LocalFanPatch.lastBranch_oracle,branchLookup] using localBit

theorem exact_at (A : Placement) :
    SourceDecisionView.Exact extended (fun B t => B = A ∧ t = source)
      (LocalFanPatch.view lastBranch) (LocalFanPatch.decision lastBranch) := by
  obtain ⟨_,done_,_⟩ := driver A
  exact (certified done_).2

theorem native_iff (A : Placement) (fs : List Frame) (u : RefState) :
    Trace (RefFire (LocalFanPatch.oracle lastBranch)) fs (refInit A source) u ↔
      Trace (Fires extended source) fs (refInit A source) u :=
  SourceDecisionView.exact_iff_traces.mp (exact_at A) ⟨rfl,rfl⟩ fs u

/-- At any finite physical prefix lift the actual frames from the source
    translation; conversely every strict source-table prefix has precisely
    the following charged execution on the branch-labelled physical net. -/
theorem prefixes (A : Placement) (cs : List Charge) (h : Graph (LocalFanPatch.Node LastBranchDecision.Request)) :
    Trace (Fire (LocalFanPatch.machine lastBranch)) cs (graphOf ((LocalFanPatch.implementation lastBranch).initial A source)) h ↔
    ∃ fs r, Trace (Fires extended source) fs (refInit A source) r ∧
      cs = fs.map GroupedReferenceProjection.charge ∧ graphOf (LocalFanPatch.decode lastBranch r) = h := by
  rw [← LocalFanPatch.init_eq lastBranch closed]
  constructor
  · intro physical
    obtain ⟨fs,r,path,paid,rep⟩ := LocalFanPatch.physical_trace lastBranch (r := refInit A source)
      (compileRoot_wellFormed A source closed) physical
    exact ⟨fs,r,(native_iff A fs r).mp path,paid,rep⟩
  · rintro ⟨fs,r,path,rfl,rfl⟩
    exact LocalFanPatch.native_trace lastBranch ((native_iff A fs r).mpr path)

/-- All maximal schedules of the improved local rule return D. Compare work
    with the independent source-table execution, for every marking. -/
theorem maximal (A : Placement) (run : MaximalRun (RunStep (LocalFanPatch.implementation lastBranch))
    (start _ A source closed) out) :
    ∃ h, out = some (steps A,h) ∧ LocalFanPatch.bareRoot h.val = some dupTerm ∧
      source.NormalFormOf dupTerm ∧ ∀ {cs}, Trace (LiveFire (LocalFanPatch.implementation lastBranch)) cs
        (start _ A source closed) h → Cost.work 0 cs = steps A := by
  obtain ⟨z,done_,len,verify,_⟩ := driver A
  obtain ⟨strict,exact⟩ := certified done_
  have ⟨halt,_,nf⟩ := (AmbientResultCertificate.exists_verify_iff closed (labels done_).steps).mp ⟨_,_,verify⟩
  have native := (SourceDecisionView.exact_iff_traces.mp exact ⟨rfl,rfl⟩ _ _).mpr strict
  have end_ := (ref_terminal_iff (LocalFanPatch.oracle lastBranch) z).mpr ((ref_terminal_iff _ z).mp halt)
  obtain ⟨h,endRun,rep,paid⟩ := LocalFanPatch.maximal lastBranch closed native end_ run
  have root := congrArg (fun x => x.2.2.2.2) (checked done_)
  have count : z.past.reverse.length = steps A := by simpa only [List.length_reverse] using len
  exact ⟨h,count ▸ endRun,rep ▸ (LocalFanPatch.bareRoot_decode ..).trans root,nf,
    fun tr => by simpa only [noManagers,count] using paid tr⟩

end S8S10.PortOrigin.LastBranchSourceCoverage
