import S8S10.SourceTableReference
import S8S10.OracleSpecTransport
import S8S10.FrontCopyObserverSpec

namespace S8S10.PortOrigin.SourceTableProblem

open Schedule (Trace Steps Terminal)
open SourceTableSemantics (Reader Fires Compatible)
open SourceTableReference (Coherent Covered paired answer completion_iff)
open SourcePrefixReplay (completeWith)
open FrontCopyFanHistory (compareRequests)

def Coverage (R : Reader) : Prop := ∀ {t}, t.Closed → ∀ A, Covered R A t

/-- The terminal test inspects the entire native net. In particular, a
    missing source table can never supply a certificate of termination. -/
def Sound (R : Reader) (obs : ReferenceObservation) : Prop := ∀ {A t fs r}, t.Closed →
  Trace (Fires R t) fs (refInit A t) r → ReferenceCertificate.stopped r.net = true →
  ∃ v, obs.denotes r v ∧ t.NormalFormOf v

def FrozenComplete (R : Reader) (obs : ReferenceObservation) : Prop := ∀ {t v}, t.Closed →
  t.NormalFormOf v → ∃ fs r, Trace (Fires R t) fs (refInit allLAPP t) r ∧
    ReferenceCertificate.stopped r.net = true ∧ obs.denotes r v

/-- Count the actual scheduled reference interactions, including structural
    and garbage interactions. Only deciding which fan patch to use is free. -/
def Work (R : Reader) (B : Implementation L M) (F : Cost.Bound) : Prop :=
  ∀ {A t fs r cs h} (ct : t.Closed), Trace (Fires R t) fs (refInit A t) r →
    ReferenceCertificate.stopped r.net = true →
    Trace (LiveFire B) cs (start B A t ct) h → Terminal (RunStep B) h →
    Cost.work (managerCount (B.initial A t)) cs ≤ F (compileRoot A t).nodes.length fs.length

theorem adequate_iff (consistent : Coherent R) (coverage : Coverage R) :
    ReferenceAdequate (paired R) (completeWith (answer R) fallback) obs ↔ Sound R obs ∧ FrozenComplete R obs := by
  constructor
  · intro adeq
    constructor
    · intro A t fs r ct path stop
      have native := (completion_iff (fallback := fallback) consistent (coverage ct A) ct).mpr path
      exact adeq.sound ct native.steps ((ReferenceCertificate.stopped_iff ..).mp stop)
    · intro t v ct nf
      obtain ⟨_,r,path,stop,read⟩ := adeq.frozenComplete ct nf
      obtain ⟨fs,tr,_⟩ := path.labels
      exact ⟨fs,r,(completion_iff consistent (coverage ct _) ct).mp tr,(ReferenceCertificate.stopped_iff ..).mpr stop,read⟩
  · rintro ⟨sound,frozen⟩
    refine ⟨SourceTableReference.answers consistent coverage fallback,compileRoot_wellFormed,?_,?_⟩
    · intro A t k r ct path stop
      obtain ⟨_,tr,_⟩ := path.labels
      exact sound ct ((completion_iff consistent (coverage ct A) ct).mp tr) ((ReferenceCertificate.stopped_iff ..).mpr stop)
    · intro t v ct nf
      obtain ⟨fs,r,path,stop,read⟩ := frozen ct nf
      exact ⟨fs.length,r,((completion_iff consistent (coverage ct _) ct).mpr path).steps,
        (ReferenceCertificate.stopped_iff ..).mp stop,read⟩

theorem cost_iff (consistent : Coherent R) (coverage : Coverage R) :
    CostBound (completeWith (answer R) fallback) B F ↔ Work R B F := by
  constructor
  · intro bound A t fs r cs h ct path stop actual ended
    exact bound A t ct _ r cs h ((completion_iff consistent (coverage ct A) ct).mpr path).steps
      ((ReferenceCertificate.stopped_iff ..).mp stop) actual ended
  · intro bound A t ct k r cs h path stop actual ended
    obtain ⟨fs,tr,rfl⟩ := path.labels
    exact bound ct ((completion_iff consistent (coverage ct A) ct).mp tr)
      ((ReferenceCertificate.stopped_iff ..).mpr stop) actual ended

/-- A local implementation and its observer are arbitrary. The public
    problem separates source adequacy and physical work from the labelled
    scheduling refinement. Agreement with FrontCopy is not assumed. -/
theorem meets_iff {B : Implementation L M} {read : Observer L M} (consistent : Coherent R) (coverage : Coverage R) :
    let o := completeWith (answer R) fallback
    MeetsSpec (paired R) o B I read F obs ↔
      Sound R obs ∧ FrozenComplete R obs ∧ Work R B F ∧
        ∃ sim : Refinement o B read obs,
          (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
          (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  dsimp only
  rw [MeetsSpec,adequate_iff consistent coverage,cost_iff consistent coverage,and_assoc]

/-- The FrontCopy-specific proof starts here. When tables provide every
    answer, any fallback has exactly the same reachable decisions. -/
theorem agrees_front (ok : Compatible R) (consistent : Coherent R) (coverage : Coverage R)
    (fallback : Oracle) : OracleTransport.AgreeOnRuns compareRequests (completeWith (answer R) fallback) := by
  have self : OracleTransport.AgreeOnRuns compareRequests (completeWith (answer R) compareRequests) := by
    intro A t r k ct pre p n live
    cases h : answer R r p n with
    | none => simp [completeWith,h]
    | some b =>
      obtain ⟨_,_,table,sel⟩ := (SourceTableReference.reachable_answer ok ct pre).mp h
      simpa [completeWith,h] using ok.agrees ct pre table sel
  intro A t r k ct pre p n live
  obtain ⟨fs,path,_⟩ := pre.labels
  have strict := (completion_iff consistent (coverage ct A) ct).mp
    ((self.trace_iff ct (.nil (s := refInit A t))).mp path)
  obtain ⟨b,why⟩ := coverage ct A strict live
  have hit := (SourceTableReference.reachable_answer ok ct pre).mpr why
  obtain ⟨_,_,table,sel⟩ := why
  simpa [completeWith,hit] using ok.agrees ct pre table sel

/-- For this candidate every native commit is one paid physical step.
    This calculation compares *independently* chosen complete schedules.
    It applies already to partial readers on their certified terminal paths. -/
theorem front_work_iff (ok : Compatible R) : Work R FrontCopyMachine.implementation F ↔
    ∀ {A t fs r}, t.Closed → Trace (Fires R t) fs (refInit A t) r →
      ReferenceCertificate.stopped r.net = true → fs.length ≤ F (compileRoot A t).nodes.length fs.length := by
  constructor
  · intro work A t fs r ct path stop
    have run := ((SourceTableSemantics.explained_iff ok ct (.nil (s := refInit A t))).mp path).1.steps
    have halt := (ReferenceCertificate.stopped_iff compareRequests r).mp stop
    let sim := FrontCopyFanRefinement.refinement
    obtain ⟨g,actual,rel⟩ := sim.replay_length FrontCopyMachine.commit_visible (sim.initial A t ct) run
    have ended := sim.coupled_halt FrontCopyMachine.commit_visible rel halt
    obtain ⟨cs,physical,_⟩ := actual.labels
    have paid := work ct path stop physical ended
    rwa [FrontCopyFanRefinement.work_eq_reference ct run halt physical ended] at paid
  · intro bound A t fs r cs h ct path stop actual ended
    have run := ((SourceTableSemantics.explained_iff ok ct (.nil (s := refInit A t))).mp path).1.steps
    rw [FrontCopyFanRefinement.work_eq_reference ct run ((ReferenceCertificate.stopped_iff ..).mp stop) actual ended]
    exact bound ct path stop

/-- The local implementation discharges the operational refinement for any
    covered compatible table semantics. The two UTLC claims and the chosen
    cost inequality remain independently quantified obligations. -/
theorem front_meets_iff (ok : Compatible R) (consistent : Coherent R) (coverage : Coverage R)
    {read : FrontCopyObserverSpec.Reader} (observation : FrontCopyObserverSpec.Agreement read obs) :
    MeetsSpec (paired R) (completeWith (answer R) fallback) FrontCopyMachine.implementation
      FrontCopyFanRefinement.interpretation read F obs ↔
    Sound R obs ∧ FrozenComplete R obs ∧
      ∀ {A t fs r}, t.Closed → Trace (Fires R t) fs (refInit A t) r →
        ReferenceCertificate.stopped r.net = true → fs.length ≤ F (compileRoot A t).nodes.length fs.length := by
  have eq : OracleTransport.AgreeOnRuns compareRequests (completeWith (answer R) fallback) :=
    agrees_front ok consistent coverage fallback
  constructor
  · intro met
    obtain ⟨sound,frozen⟩ := (adequate_iff consistent coverage).mp met.1
    exact ⟨sound,frozen,(front_work_iff ok).mp ((cost_iff consistent coverage).mp met.2.1)⟩
  · rintro ⟨sound,frozen,bound⟩
    let o := completeWith (answer R) fallback
    have base : ReferenceAdequate (paired R) o obs := (adequate_iff consistent coverage).mpr ⟨sound,frozen⟩
    have work : CostBound o FrontCopyMachine.implementation F :=
      (cost_iff consistent coverage).mpr ((front_work_iff ok).mpr bound)
    apply eq.meets_iff.mp
    refine ⟨?_,?_,FrontCopyObserverSpec.refinement observation,?_,fun _ _ _ _ _ site => site⟩
    · refine ⟨?_,compileRoot_wellFormed,?_,?_⟩
      · intro r p n A t k ct pre live
        rw [eq ct pre p n live]
        exact base.answers ct ((eq.steps_iff ct).mp pre) live
      · intro A t k r ct pre halt
        exact base.sound ct ((eq.steps_iff ct).mp pre) ((ref_terminal_iff o r).mpr ((ref_terminal_iff _ r).mp halt))
      · intro t v ct nf
        obtain ⟨k,r,path,halt,readAt⟩ := base.frozenComplete ct nf
        exact ⟨k,r,(eq.steps_iff ct).mpr path,(ref_terminal_iff _ r).mpr ((ref_terminal_iff o r).mp halt),readAt⟩
    · intro A t ct k r cs h pre halt actual ended
      exact work A t ct k r cs h ((eq.steps_iff ct).mp pre)
        ((ref_terminal_iff o r).mpr ((ref_terminal_iff _ r).mp halt)) actual ended
    · intro r g rel
      show Graph.mapLabels GroupedRequestMachine.eraseTag g.val = graphOf r.net
      rw [← rel.1.2]
      exact congrArg graphOf (GroupedRequestMachine.erase_decorate ..)

end S8S10.PortOrigin.SourceTableProblem
