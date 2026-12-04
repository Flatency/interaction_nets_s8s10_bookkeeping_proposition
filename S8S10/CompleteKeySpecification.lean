import S8S10.CompleteKeyDecisions
import S8S10.TotalProducerPolicy

namespace S8S10.PortOrigin.CompleteKeySpecification

open CompleteKeyReference (Reports reader)
open CompleteKeyDecisions (fixed agrees)
open SourceTableSemantics (Fires)
open ReachableSourceReference (Determined closedInputs Represents)
open SourceTableReference (paired)
open Schedule (Trace Steps MaximalRun Unlabelled Terminal)

def Halt (D : Reports) (A : Placement) (t : Term) (fs : List Frame) (z : RefState) : Prop :=
  Trace (Fires (reader D) t) fs (refInit A t) z ∧ NoActivePair nativeSignature z.net

/-- Reference contract, solely in terms of the chosen source relation,
    the native net including garbage, and the chosen root observer. -/
structure Contract (D : Reports) (obs : ReferenceObservation) : Prop where
  choices : Determined (reader D) closedInputs
  sound : ∀ {A t fs z}, t.Closed → Halt D A t fs z → ∃ v, obs.denotes z v ∧ t.NormalFormOf v
  conservative : ∀ {t v}, t.Closed → t.NormalFormOf v → ∃ fs z, Halt D allLAPP t fs z

theorem specification (D : Reports) (obs : ReferenceObservation) :
    (∃ o, Represents (reader D) closedInputs o ∧ ReferenceAdequate (paired (reader D)) o obs) ↔ Contract D obs := by
  constructor
  · rintro ⟨o,rep,ok⟩
    refine ⟨(ReachableSourceReference.exists_iff (fun h => h)).mp ⟨o,rep⟩,?_,?_⟩
    · intro A t fs z ct stop
      exact ok.sound ct ((rep ct fs z).mpr stop.1).steps ((ref_terminal_iff o z).mpr stop.2)
    · intro t v ct norm
      obtain ⟨_,z,steps,halt,_⟩ := ok.frozenComplete ct norm
      obtain ⟨fs,tr,_⟩ := steps.labels
      exact ⟨fs,z,(rep ct fs z).mp tr,(ref_terminal_iff o z).mp halt⟩
  · intro spec
    obtain ⟨o,rep⟩ := (ReachableSourceReference.exists_iff (fun h => h)).mpr spec.choices
    refine ⟨o,rep,{answers := rep.answers,sound := ?_,frozenComplete := ?_}⟩
    · intro A t steps z ct pre stop
      obtain ⟨fs,tr,_⟩ := pre.labels
      exact spec.sound ct ⟨(rep ct fs z).mp tr,(ref_terminal_iff o z).mp stop⟩
    · intro t v ct nf
      obtain ⟨fs,z,halt⟩ := spec.conservative ct nf
      obtain ⟨w,answer,read⟩ := spec.sound ct halt
      exact ⟨fs.length,z,((rep ct fs z).mpr halt.1).steps,(ref_terminal_iff _ _).mpr halt.2,read.unique nf ▸ answer⟩

abbrev seed (A : Placement) (t : Term) := CompiledSiteNames.seed (SourcePlacementRecovery.fromGraph (compileRoot A t)) t
abbrev decorated (A : Placement) (t : Term) (z : RefState) :=
  graphOf (TotalProducerPolicy.decode (compileRoot A t) (seed A t) z)

/-- The stopping and scheduling conclusion needs only decided reachable
    choices. It does not presuppose a source result, simulation, fairness
    or a Lévy-optimal evaluation. Full producer names are retained. -/
theorem all_schedules (decisions : Determined (reader D) closedInputs) (ct : t.Closed)
    (one : Halt D A t fs z) (run : MaximalRun (Unlabelled (Fires (reader D) t)) (refInit A t) out) :
    ∃ u, out = some (fs.length,u) ∧ decorated A t u = decorated A t z ∧ graphOf u.net = graphOf z.net ∧
      ∃ other, Halt D A t other u ∧
        (TotalProducerPolicy.events (compileRoot A t) (seed A t) [] other).Perm
          (TotalProducerPolicy.events (compileRoot A t) (seed A t) [] fs) := by
  let o := fixed D A t
  have same : SourceAllowedRuns.AgreesFrom (refInit A t) (RefFire o) (Fires (reader D) t) := by
    intro k r prior f u
    exact agrees ct decisions prior
  have path := (SourceAllowedRuns.AgreesFrom.traces same .nil).mpr one.1
  have stop : Terminal (RefStep o) z := (ref_terminal_iff o z).mpr one.2
  have all_ := (SourceAllowedRuns.AgreesFrom.maximal same).mpr run
  have wf := compileRoot_wellFormed A t ct
  obtain ⟨u,eq,marked,bare⟩ := TotalProducerPolicy.all_schedules (r := refInit A t)
    (g := compileRoot A t) (base := seed A t) (choose := CompleteKeyDecisions.choose D t (compileRoot A t)) wf path.steps stop all_
  refine ⟨u,eq,marked,bare,?_⟩
  rw [eq] at all_
  cases all_ with
  | finite steps done_ =>
    obtain ⟨other,tr,_⟩ := steps.labels
    exact ⟨other,⟨(SourceAllowedRuns.AgreesFrom.traces same .nil).mp tr,(ref_terminal_iff o _).mp done_⟩,
      (TotalProducerPolicy.completed_events (r := refInit A t) (g := compileRoot A t) (base := seed A t)
        (choose := CompleteKeyDecisions.choose D t (compileRoot A t)) wf tr path done_ stop).2⟩

/-- Arbitrary APP/LAPP annotations are sound whenever the whole graph
    halts. Source normalizability provides a halt for the all-LAPP case. -/
theorem result (spec : Contract D obs) (ct : t.Closed) (one : Halt D A t fs z)
    (run : MaximalRun (Unlabelled (Fires (reader D) t)) (refInit A t) out) :
    ∃ u v, out = some (fs.length,u) ∧ decorated A t u = decorated A t z ∧ t.NormalFormOf v ∧
      (∀ w, obs.denotes u w ↔ w = v) ∧ (∀ w, obs.denotes z w ↔ w = v) := by
  obtain ⟨u,eq,same,_,_,stop,_⟩ := all_schedules spec.choices ct one run
  obtain ⟨v,read,nf⟩ := spec.sound ct one
  obtain ⟨v',read',nf'⟩ := spec.sound ct stop
  have atU : obs.denotes u v := nf'.unique nf ▸ read'
  refine ⟨u,v,eq,same,nf,fun _ => ⟨fun h => obs.unique h atU,fun e => e ▸ atU⟩,
    fun _ => ⟨fun h => obs.unique h read,fun e => e ▸ read⟩⟩

theorem for_oracle (rep : Represents (reader D) closedInputs o) :
    ReferenceAdequate (paired (reader D)) o obs ↔ Contract D obs := by
  constructor
  · intro ok
    exact (specification D obs).mp ⟨o,rep,ok⟩
  · intro spec
    obtain ⟨_,other,valid⟩ := (specification D obs).mpr spec
    exact (rep.observer_iff obs).mpr ((other.observer_iff obs).mp valid)

theorem implementation_iff {B : Implementation L M} {I : Interpretation L M} {phys : Observer L M}
    (rep : Represents (reader D) closedInputs o) :
    MeetsSpec (paired (reader D)) o B I phys F obs ↔
      Contract D obs ∧ SourceTableProblem.Work (reader D) B F ∧ ∃ sim : Refinement o B phys obs,
        (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
        (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  rw [MeetsSpec,for_oracle rep,rep.work_iff]

theorem conservative_schedules (spec : Contract D obs) (ct : t.Closed) (nf : t.NormalFormOf v) :
    ∃ n, ∀ {out}, MaximalRun (Unlabelled (Fires (reader D) t)) (refInit allLAPP t) out →
      ∃ u, out = some (n,u) ∧ ∀ w, obs.denotes u w ↔ w = v := by
  obtain ⟨fs,z,stop⟩ := spec.conservative ct nf
  refine ⟨fs.length,fun run => ?_⟩
  obtain ⟨u,a,eq,_,nf',root,_⟩ := result spec ct stop run
  exact ⟨u,eq,nf'.unique nf ▸ root⟩

end S8S10.PortOrigin.CompleteKeySpecification
