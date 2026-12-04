import S8S10.SourceReadJoin
import S8S10.AmbientResultCertificate

namespace S8S10.PortOrigin.SourceReadAdequacy

open SourceReadMachine (Fires)
open FrontCopyFanHistory (compareRequests)
open FrontCopyMachine (implementation)
open Schedule (Steps Trace Terminal MaximalRun)

/-- Transport a covered native trace into the source-defined relation.
    The lookup budget bounds the search for each separate source window. -/
theorem of_covered (ct : t.Closed) (cover : NativeCoverageTree.Covered
    (SingleIdentityScheduleAudit.lookup m) compareRequests (refInit A t))
    (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (RefFire compareRequests) fs r u) : Trace (Fires t) fs r u := by
  apply (SourceReadMachine.trace_iff ct pre).mpr
  refine ⟨path,m,(TraceSourceJoin.accepts_iff_contacts ..).mpr ?_⟩
  intro c mem
  obtain ⟨_,here⟩ := TraceSourceJoin.reached pre path c mem
  obtain ⟨live,answer⟩ := TraceContactCommit.realized path c mem
  exact (cover here live).trans (congrArg some answer)

/-- At an input admitting a source-justified run to a genuine net normal
    form, every finite physical schedule can be replayed with source
    evidence; the retained-root read agrees at its actual observation point. -/
theorem physical_prefix (ct : t.Closed) (done_ : Trace (Fires t) xs (refInit A t) v)
    (stop : ReferenceCertificate.stopped v.net = true)
    (pre : Trace (Fires t) ys (refInit A t) r)
    (actual : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FrontCopyReplay.decode r)) target) :
    ∃ fs u, Trace (Fires t) fs r u ∧ cs = fs.map GroupedReferenceProjection.charge ∧
      graphOf (FrontCopyReplay.decode u) = target ∧
      (∀ fuel, FrontCopyTerminal.atFuel u fuel = GroupedKeyedObservation.atFuel target fuel) ∧
      ∀ term, FrontCopyTerminal.fanObservation.denotes u term ↔ RetainedRoot.physical target term := by
  have reached := ((SourceReadMachine.explained_iff ct (.nil (s := refInit A t))).mp pre).1.steps
  obtain ⟨m,cover⟩ := SourceReadMachine.uniform_of_halt ct done_
    ((ReferenceCertificate.stopped_iff compareRequests v).mp stop)
  obtain ⟨fs,u,path,paid,ge,fuel,root⟩ := FrontCopyPrefixRead.lift ct reached actual
  exact ⟨fs,u,of_covered ct cover reached path,paid,ge,fuel,root⟩

/-- The certificate checks a genuine halted graph, a retained read, and
    an ordinary beta script. No input normalization hypothesis is needed.
    Physical work can be compared with *any* maximal strict source run. -/
theorem result (ct : t.Closed) (path : Trace (Fires t) xs (refInit A t) r)
    (check : AmbientResultCertificate.verify r depth moves = some w) :
    t.NormalFormOf w ∧
    (∃ k h, Steps (RunStep implementation) k (start implementation A t ct) h ∧
      Terminal (RunStep implementation) h ∧ AmbientCopySpec.physical h.val w ∧
      ∀ out, MaximalRun (RunStep implementation) (start implementation A t ct) out → out = some (k,h)) ∧
    ∀ {out cs h}, MaximalRun (SourceReadJoin.Step t) (refInit A t) out →
      Trace (LiveFire implementation) cs (start implementation A t ct) h → Terminal (RunStep implementation) h →
      ∃ u, out = some (Cost.work (managerCount (implementation.initial A t)) cs,u) := by
  have native := ((SourceReadMachine.explained_iff ct (.nil (s := refInit A t))).mp path).1.steps
  obtain ⟨halt,read,nf⟩ := (AmbientResultCertificate.exists_verify_iff ct native).mp ⟨depth,moves,check⟩
  refine ⟨nf,schedules_of_reference (FrontCopyObserverSpec.refinement AmbientCopySpec.agreement) ct native halt read,?_⟩
  intro out cs h strictRun actual stopped
  have stopStrict : Terminal (SourceReadJoin.Step t) r := by
    rintro v ⟨f,edge⟩
    exact halt v ⟨f,SourceReadMachine.native ct native edge⟩
  obtain ⟨u,_,same,_,_,_⟩ := SourceReadJoin.maximal ct (.nil (s := refInit A t)) path stopStrict strictRun
  exact ⟨u,(FrontCopyFanRefinement.work_eq_reference ct native halt actual stopped).symm ▸ same⟩

end S8S10.PortOrigin.SourceReadAdequacy
