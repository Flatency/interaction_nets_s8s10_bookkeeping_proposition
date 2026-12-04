import S8S10.InputGraphMeetingSpec
import S8S10.SourceAllowedRuns

namespace S8S10.PortOrigin.InputGraphReferenceSubstitution

open SourceAllowedRuns (Allowed Admission AgreesFrom)
open Schedule (Steps Unlabelled)
open HistoryOracle (LiveFan)
open ProducerBindingTransport (key)
open SourceTableSemantics (Justifies)
open SourceReportSchedules (reader)

def recognized (r : RefState) (p n : Nat) : Bool := (key r p n).any fun k =>
  (GroupedLambdaSockets.fromKey r.initialNet k).isSome || (CopiedFanReports.site r.initialNet k).isSome

/-- A recognized native producer must supply actual input-graph evidence.
    Absence of a source witness there cannot trigger the old admission rule. -/
def useAt (t : Term) (old : Admission) : Admission := fun r p n b =>
  if recognized r p n then Justifies (reader InputGraphMeetingSpec.computed) t r p n b else old r p n b

/-- Only check the new evidence at live sites in its declared domain, on
    prefixes of the old relation. This suffices even for a partial or
    nondeterministic old admission. -/
theorem substitute (old : Admission) {seed : RefState}
    (exactAt : ∀ {m r p n}, Steps (Unlabelled (Allowed old)) m seed r → LiveFan r p n →
      recognized r p n = true → ∀ b,
        Justifies (reader InputGraphMeetingSpec.computed) t r p n b ↔ old r p n b) :
    AgreesFrom seed (Allowed (useAt t old)) (Allowed old) := by
  intro m r pre f u
  have same (p n) (live : LiveFan r p n) (b) : useAt t old r p n b ↔ old r p n b := by
    cases e : recognized r p n <;> simp only [useAt,e,Bool.false_eq_true,↓reduceIte]
    exact exactAt pre live e b
  constructor
  · rintro ⟨raw,legal⟩; refine ⟨raw,fun d bit => ?_⟩
    obtain ⟨_,one⟩ := raw
    exact (same _ _ (SourcePrefixReplay.fan_active one bit) d).mp (legal d bit)
  · rintro ⟨raw,legal⟩; refine ⟨raw,fun d bit => ?_⟩
    obtain ⟨_,one⟩ := raw
    exact (same _ _ (SourcePrefixReplay.fan_active one bit) d).mpr (legal d bit)

end S8S10.PortOrigin.InputGraphReferenceSubstitution
