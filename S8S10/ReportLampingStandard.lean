import S8S10.LampingReferenceFactor
import S8S10.NativeHaltCriterion
import S8S10.UnboundedSchedules

namespace S8S10.PortOrigin.ReportLampingStandard

open LampingReferenceFactor (Relation Reach Forward Backward RedexProgress Cleanup initial)
open SourceReportSchedules (Reports completion reader)
open PositiveReportSupport (confirmed)
open ReachableSourceReference (Represents closedInputs)
open Schedule (Terminal)
open AddressLampingPaths (Covered)

noncomputable abbrev policy (D : Reports) := completion (confirmed D)

/-- A specification-level sufficient criterion. The only fan obligation is
    coverage by the independent reports at reachable sites. Their confirmation
    provides agreement, and hence the canonical policy, without guessing an
    oracle. The graph correspondence and progress premises concern S8S10 only.
    No physical manager, implementation bound, or universal termination is
    assumed. -/
theorem reference (D : Reports) (R : Relation) (view : AddressReadback.View V) (answer : AddressReadback.Decoder V)
    (cover : PositiveReportSupport.Covered D closedInputs)
    (start : ∀ A t, t.Closed → R A t (refInit A t) (initial t))
    (forward : Forward (policy D) R) (progress : RedexProgress (policy D) R)
    (observe : ∀ {A t r g}, t.Closed → Reach (policy D) (refInit A t) r → Lamping.AG.GraphReachable (initial t) g →
      R A t r g → Terminal (RefStep (policy D)) r → Covered (AddressReadback.query view answer r) g (.inl ()))
    (backward : Backward (policy D) R) (cleanup : Cleanup (policy D) R rank) :
    Represents (reader (confirmed D)) closedInputs (policy D) ∧
    ReferenceAdequate (SourceTableReference.paired (reader (confirmed D))) (policy D) (AddressReadback.observe view answer) := by
  have rep : Represents (reader (confirmed D)) closedInputs (policy D) :=
    ReportReferenceCriteria.exact_policy (PositiveReportSupport.coverage_iff.mpr cover) (PositiveReportSupport.reconciles D)
  exact ⟨rep,LampingReferenceFactor.adequate R _ view answer rep.answers start forward progress observe backward cleanup⟩

/-- Once this reference is established, a finite whole-net halt determines
    every maximal reference schedule. The witness is counted in native
    interactions. No upstream normalization assumption applies to the run. -/
theorem schedules (base : Represents (reader (confirmed D)) closedInputs (policy D) ∧
      ReferenceAdequate (SourceTableReference.paired (reader (confirmed D))) (policy D) obs)
    (ct : t.Closed) (halt : NativeHaltCriterion.NativeHalt (confirmed D) A t fs z)
    (run : Schedule.MaximalRun (Schedule.Unlabelled (SourceTableSemantics.Fires (reader (confirmed D)) t)) (refInit A t) out) :
    ∃ u v, out = some (fs.length,u) ∧ graphOf u.net = graphOf z.net ∧ t.NormalFormOf v ∧
      (∀ w, obs.denotes u w ↔ w = v) ∧ (∀ w, obs.denotes z w ↔ w = v) :=
  NativeHaltCriterion.all_schedules ⟨PositiveReportSupport.reconciles D,
    (NativeHaltCriterion.reference_iff D obs).mp ⟨_,base⟩⟩ ct halt run

/-- A public observer can retain management information, or read a shared
    graph without materializing a tree. Once the address observation is
    adequate, this condition at reachable native halts is necessary and
    sufficient to use the other observer. It does not constrain its behavior
    at any intermediate state. -/
theorem observer_iff {o : Oracle} {model publicObs : ReferenceObservation} (base : ReferenceAdequate meaning o model) :
    ReferenceAdequate meaning o publicObs ↔
    ∀ {A t n r v}, t.Closed → Schedule.Steps (RefStep o) n (refInit A t) r →
      Terminal (RefStep o) r → model.denotes r v → publicObs.denotes r v := by
  constructor
  · intro cert A t n r v ct pre stop seen
    exact (cert.terminal_iff_normalFormOf ct pre stop).mpr ((base.terminal_iff_normalFormOf ct pre stop).mp seen)
  · intro read
    refine { answers := base.answers, sound := ?_, frozenComplete := ?_ }
    · intro A t n r ct pre stop
      obtain ⟨v,seen,nf⟩ := base.sound ct pre stop
      exact ⟨v,read ct pre stop seen,nf⟩
    · intro t v ct nf
      obtain ⟨n,r,pre,stop,seen⟩ := base.frozenComplete ct nf
      exact ⟨n,r,pre,stop,read ct pre stop seen⟩

/-- With the reference established, demanding termination for every schedule
    on an additional marking requires exactly one native halt there. The
    reverse direction rules out vacuity by constructing an infinite run
    whenever there is no reachable halt. -/
theorem one_halt_iff_every_schedule
    (base : Represents (reader (confirmed D)) closedInputs (policy D) ∧
      ReferenceAdequate (SourceTableReference.paired (reader (confirmed D))) (policy D) obs)
    (ct : t.Closed) (A : Placement) :
    (∃ fs z, NativeHaltCriterion.NativeHalt (confirmed D) A t fs z) ↔
    ∀ {out}, Schedule.MaximalRun (Schedule.Unlabelled (SourceTableSemantics.Fires (reader (confirmed D)) t)) (refInit A t) out →
      ∃ n r v, out = some (n,r) ∧ obs.denotes r v ∧ t.NormalFormOf v := by
  constructor
  · rintro ⟨fs,z,halt⟩ out run
    obtain ⟨u,v,fin,_,nf,read,_⟩ := schedules base ct halt run
    exact ⟨_,u,v,fin,(read _).mpr rfl,nf⟩
  · intro all_
    apply Classical.byContradiction
    intro no
    have endless := Schedule.divergent_maximal (R := RefStep (policy D)) (s := refInit A t) (by
      intro n r pre stop
      obtain ⟨fs,path,_⟩ := pre.labels
      exact no ⟨fs,r,(base.1 ct fs r).mp path,(ref_terminal_iff _ _).mp stop⟩)
    obtain ⟨_,_,_,impossible,_⟩ := all_ (out := none) ((ReachableSourceReference.Represents.maximal base.1 (A := A) ct).mp (.infinite endless.1))
    contradiction

/-- Optional termination requirement for every marking of every strongly
    normalizing source. It is separate from all-LAPP completeness. -/
def EveryMarkingOnSN (D : Reports) : Prop := ∀ (A : Placement) (t : Term), t.Closed →
  Acc (fun u t => Term.Beta t u) t → ∃ fs z, NativeHaltCriterion.NativeHalt (confirmed D) A t fs z

theorem sn_iff (base : Represents (reader (confirmed D)) closedInputs (policy D) ∧
      ReferenceAdequate (SourceTableReference.paired (reader (confirmed D))) (policy D) obs) :
    EveryMarkingOnSN D ↔ ∀ (A : Placement) (t : Term), t.Closed → Acc (fun u t => Term.Beta t u) t →
      ∀ {out}, Schedule.MaximalRun (Schedule.Unlabelled (SourceTableSemantics.Fires (reader (confirmed D)) t)) (refInit A t) out →
        ∃ n r v, out = some (n,r) ∧ obs.denotes r v ∧ t.NormalFormOf v :=
  ⟨fun h A t ct sn => (one_halt_iff_every_schedule base ct A).mp (h A t ct sn),
    fun h A t ct sn => (one_halt_iff_every_schedule base ct A).mpr (fun run => h A t ct sn run)⟩

end S8S10.PortOrigin.ReportLampingStandard
