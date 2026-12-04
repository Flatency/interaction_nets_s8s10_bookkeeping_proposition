import S8S10.LocalFanPatchObserver
import S8S10.AmbientResultCertificate

namespace S8S10.PortOrigin.LocalTerminalDriver

open LocalFanPatch (Policy Decisions)
open FrontCopyFanHistory (compareRequests)
open Schedule (Trace Terminal)
open SourceTableSemantics (Compatible Fires)
open AmbientCopySpec (reference)

variable {S : SourceTableSemantics.Reader} {K : Policy R}
variable {observe : Observer (Option R) Empty}

private theorem strict_iff (ok : Compatible S) (exact : Decisions K S) (ct : t.Closed) :
    Trace (Fires S t) fs (refInit A t) r ↔ Trace (RefFire compareRequests) fs (refInit A t) r := by
  apply SourceTableNativeCoverage.native_iff ok ct
  intro gs u p n path live
  let site : SourceDecisionView.Site S (fun _ t => t.Closed) := ⟨A,t,ct,gs,u,p,n,path,live⟩
  exact ⟨_,(exact site _).mpr rfl⟩

theorem frames (found : ReferenceDriver.finish? compareRequests budget (refInit A t) = some r) :
    Trace (RefFire compareRequests) r.past.reverse (refInit A t) r := by
  obtain ⟨⟨_,_,pre⟩,_⟩ := ReferenceDriver.sound found
  obtain ⟨fs,tr,_⟩ := pre.labels
  simpa only [FixedReference.past_of_trace tr,refInit,List.append_nil,List.reverse_reverse] using tr

/-- The driver's history can differ from the supplied terminal history.
    Both the actual compact graph and the reference observation transfer. -/
private theorem driver_of_halt (ok : Compatible S) (exact : Decisions K S) (ct : t.Closed)
    (tr : Trace (Fires S t) fs (refInit A t) r) (stop : ReferenceCertificate.stopped r.net = true) :
    ∃ u, ReferenceDriver.finish? compareRequests fs.length (refInit A t) = some u ∧
      u.past.length = fs.length ∧ graphOf (LocalFanPatch.decode K r) = graphOf (LocalFanPatch.decode K u) ∧
      ∀ v, reference.denotes r v ↔ reference.denotes u v := by
  have native := (strict_iff ok exact ct).mp tr
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨u,found,steps,reads⟩ := sim.drive_of_halt FrontCopyMachine.commit_visible (sim.initial A t ct)
    native.steps ((ReferenceCertificate.stopped_iff ..).mp stop)
  obtain ⟨gs,path,len⟩ := steps.labels
  have size : u.past.length = fs.length := by simp only [FixedReference.past_of_trace path,refInit,List.append_nil,List.length_reverse,len]
  have compact (xs z) := SourceDecisionView.exact_iff_traces.mp exact (A := A) ct xs z
  obtain ⟨g,rep,left,halt⟩ := LocalFanPatch.physical_halt K ct ((compact _ _).mpr tr) ((ReferenceCertificate.stopped_iff ..).mp stop)
  have stopped := (ReferenceDriver.sound found).2
  have other := (compact _ _).mpr ((strict_iff ok exact ct).mpr path)
  obtain ⟨h,eq,rep',_⟩ := LocalFanPatch.maximal K ct other
    ((ref_terminal_iff _ _).mpr ((ref_terminal_iff _ _).mp stopped)) (.finite left.steps halt)
  obtain rfl := (Prod.mk.inj (Option.some.inj eq)).2
  exact ⟨u,found,size,rep.symm.trans rep',reads⟩

/-- One independent source development and one observation of the physical
    terminal must agree with the reference. The budget is the driver's
    stopping fuel; billing uses its actual number of native interactions. -/
def CheckedTerminals (K : Policy R) (observe : Observer (Option R) Empty) (F : Cost.Bound) : Prop :=
  ∀ {A t budget r}, t.Closed → ReferenceDriver.finish? compareRequests budget (refInit A t) = some r →
    (∃ depth moves v, AmbientResultCertificate.verify r depth moves = some v ∧ observe (graphOf (LocalFanPatch.decode K r)) v) ∧
    r.past.length ≤ F (compileRoot A t).nodes.length r.past.length

def FrozenHalts : Prop := ∀ {t v}, t.Closed → t.NormalFormOf v →
  ∃ budget r, ReferenceDriver.finish? compareRequests budget (refInit allLAPP t) = some r

/-- Once exact local pairing with the independent source tables is proved,
    the public spec is equivalent to a check on each terminating driver and
    termination of the frozen driver on inputs that admit a beta NF. -/
theorem meets_iff (ok : Compatible S) (exact : Decisions K S) (fallback : Oracle)
    (unique : ∀ {g v w}, observe g v → observe g w → v = w) :
    MeetsSpec (SourceTableReference.paired S) (SourcePrefixReplay.completeWith (SourceTableReference.answer S) fallback)
      (LocalFanPatch.implementation K) (LocalFanPatch.interpretation K) observe F reference ↔
      CheckedTerminals K observe F ∧ FrozenHalts := by
  constructor
  · intro met
    have reads : LocalFanPatch.Reads K S observe reference := LocalFanPatch.reads_of_meets K exact fallback met
    obtain ⟨sound,frozen,work⟩ := (LocalFanPatch.meets_iff K exact reads fallback).mp met
    constructor
    · intro A t budget r ct found
      have native := frames found
      have path := (strict_iff ok exact ct).mpr native
      have halt := (ReferenceDriver.sound found).2
      have stopped := (ReferenceCertificate.stopped_iff ..).mpr halt
      obtain ⟨v,ref,nf⟩ := sound ct path stopped
      obtain ⟨d,xs,cert⟩ := (AmbientResultCertificate.exists_verify_iff ct native.steps).mpr ⟨halt,ref,nf⟩
      exact ⟨⟨d,xs,v,cert,(reads ct path stopped v).mpr ref⟩,by simpa only [List.length_reverse] using work ct path stopped⟩
    · intro t v ct nf
      obtain ⟨fs,r,tr,stop,_⟩ := frozen ct nf
      obtain ⟨u,driver,_⟩ := driver_of_halt ok exact ct tr stop
      exact ⟨fs.length,u,driver⟩
  · rintro ⟨checked,frozen⟩
    have terminal {A t fs r} (ct : t.Closed) (tr : Trace (Fires S t) fs (refInit A t) r)
        (stop : ReferenceCertificate.stopped r.net = true) :
        (∃ v, reference.denotes r v ∧ t.NormalFormOf v ∧ observe (graphOf (LocalFanPatch.decode K r)) v) ∧
        fs.length ≤ F (compileRoot A t).nodes.length fs.length := by
      obtain ⟨u,driver,len,rep,same⟩ := driver_of_halt ok exact ct tr stop
      obtain ⟨⟨d,xs,v,cert,read⟩,work⟩ := checked ct driver
      obtain ⟨_,ref,nf⟩ := (AmbientResultCertificate.exists_verify_iff ct (frames driver).steps).mp ⟨d,xs,cert⟩
      exact ⟨⟨v,(same v).mpr ref,nf,rep ▸ read⟩,len ▸ work⟩
    have reads : LocalFanPatch.Reads K S observe reference := by
      intro A t fs r ct tr stop v
      obtain ⟨⟨w,ref,_,read⟩,_⟩ := terminal ct tr stop
      exact ⟨fun h => unique read h ▸ ref,fun h => reference.unique ref h ▸ read⟩
    apply (LocalFanPatch.meets_iff K exact reads fallback).mpr
    refine ⟨?_,?_,fun ct tr stop => (terminal ct tr stop).2⟩
    · intro A t fs r ct tr stop
      obtain ⟨⟨v,ref,nf,_⟩,_⟩ := terminal ct tr stop
      exact ⟨v,ref,nf⟩
    · intro t v ct nf
      obtain ⟨budget,r,driver⟩ := frozen ct nf
      have tr := (strict_iff ok exact ct).mpr (frames driver)
      have stop := (ReferenceCertificate.stopped_iff ..).mpr (ReferenceDriver.sound driver).2
      obtain ⟨⟨w,ref,other,_⟩,_⟩ := terminal ct tr stop
      exact ⟨_,r,tr,stop,other.unique nf ▸ ref⟩

end S8S10.PortOrigin.LocalTerminalDriver
