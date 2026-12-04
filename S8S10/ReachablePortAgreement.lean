import S8S10.ReportLampingStandard

namespace S8S10.PortOrigin.ReachablePortAgreement

open SourceDecisionView (Site Inputs)
open SourceTableSemantics (Reader Justifies Fires)
open ReachableSourceReference (Represents closedInputs)
open Schedule (Steps Unlabelled)
open SourceTableReference (paired)

/-- An alternative reading (for example by paths through a Lamping graph)
    need only justify the same moves at the live pairs of the first reader.
    It may use different histories and tables, or differ on unreachable nets. -/
def Same (R S : Reader) (P : Inputs) : Prop :=
  ∀ (c : Site R P) d, c.allows d ↔ Justifies S c.term c.state c.positive c.negative d

theorem agrees (same : Same R S P) (input : P A t) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires S t) (Fires R t) := by
  intro k r pre f u
  obtain ⟨fs,path,_⟩ := pre.labels
  have on {p n} (live : HistoryOracle.LiveFan r p n) (d : Bool) :
      Justifies R t r p n d ↔ Justifies S t r p n d := same ⟨A,t,input,fs,r,p,n,path,live⟩ d
  constructor
  · rintro ⟨⟨o,native⟩,bit⟩
    exact ⟨⟨o,native⟩,fun d hit => (on (SourcePrefixReplay.fan_active native hit) d).mpr (bit d hit)⟩
  · rintro ⟨⟨o,native⟩,bit⟩
    exact ⟨⟨o,native⟩,fun d hit => (on (SourcePrefixReplay.fan_active native hit) d).mp (bit d hit)⟩

theorem represents (same : Same R S P) : Represents R P o ↔ Represents S P o := by
  constructor
  · intro old A t input fs s
    exact (old input fs s).trans (SourceAllowedRuns.AgreesFrom.traces (agrees same input) .nil).symm
  · intro newer A t input fs s
    exact (newer input fs s).trans (SourceAllowedRuns.AgreesFrom.traces (agrees same input) .nil)

/-- With a certified presentation in hand this live-port obligation is
    necessary as well as sufficient. The quantifier on the right mentions
    no oracle, and uses only prefixes admitted by the first reader. -/
theorem exact_iff (old : Represents R P o) : Represents S P o ↔ Same R S P := by
  refine ⟨fun newer c d => ?_,fun same => (represents same).mp old⟩
  have path := (newer c.allowed _ _).mp ((old c.allowed _ _).mpr c.path)
  let other : Site S P := ⟨c.placement,c.term,c.allowed,c.frames,c.state,c.positive,c.negative,path,c.live⟩
  exact (ReachableSourceReference.represents_iff.mp old c d).trans
    (ReachableSourceReference.represents_iff.mp newer other d).symm

theorem reference (same : Same R S closedInputs) :
    (Represents R closedInputs o ∧ ReferenceAdequate (paired R) o obs) ↔
    (Represents S closedInputs o ∧ ReferenceAdequate (paired S) o obs) := by
  constructor
  · intro ⟨old,base⟩
    have newer : Represents S closedInputs o := (represents same).mp old
    exact ⟨newer,newer.answers,base.initialWF,base.sound,base.frozenComplete⟩
  · intro ⟨newer,base⟩
    have old : Represents R closedInputs o := (represents same).mpr newer
    exact ⟨old,old.answers,base.initialWF,base.sound,base.frozenComplete⟩

/-- Once the first reference/observer pair is established, these two
    independent correspondences are necessary and sufficient for the new
    pair to specify the same oracle. Terminal root reads may retain sharing.
    No preservation of an intermediate root read is required. -/
theorem change_reference {model publicObs : ReferenceObservation}
    (base : Represents R closedInputs o ∧ ReferenceAdequate (paired R) o model) :
    (Represents S closedInputs o ∧ ReferenceAdequate (paired S) o publicObs) ↔
      Same R S closedInputs ∧
      ∀ {A t n r v}, t.Closed → Steps (RefStep o) n (refInit A t) r →
        Schedule.Terminal (RefStep o) r → model.denotes r v → publicObs.denotes r v := by
  constructor
  · rintro ⟨rep,other⟩
    have same := (exact_iff base.1).mp rep
    have old := (reference same).mpr ⟨rep,other⟩
    exact ⟨same,(ReportLampingStandard.observer_iff base.2).mp old.2⟩
  · rintro ⟨same,atRoot⟩
    exact (reference same).mp ⟨base.1,(ReportLampingStandard.observer_iff base.2).mpr atRoot⟩

theorem implementation {B : Implementation L M} {I : Interpretation L M} {phys : Observer L M}
    (same : Same R S closedInputs) :
    (Represents R closedInputs o ∧ MeetsSpec (paired R) o B I phys F obs) ↔
    (Represents S closedInputs o ∧ MeetsSpec (paired S) o B I phys F obs) := by
  constructor
  · rintro ⟨rep,base,cost,sim⟩
    obtain ⟨newer,base'⟩ := (reference same).mp ⟨rep,base⟩
    exact ⟨newer,base',cost,sim⟩
  · rintro ⟨rep,base,cost,sim⟩
    obtain ⟨old,base'⟩ := (reference same).mpr ⟨rep,base⟩
    exact ⟨old,base',cost,sim⟩

end S8S10.PortOrigin.ReachablePortAgreement
