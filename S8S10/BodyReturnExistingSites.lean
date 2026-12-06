import S8S10.BodyReturnCompiledSupport
import S8S10.RepeatedTrace

namespace S8S10.PortOrigin.BodyReturnExistingSites

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The two already-existing eight-step schedules contain no fan decision.
Consequently their actual waiting sites are reachable for any public reader. -/
private theorem unpaired (path : Schedule.Steps (RefStep o) n r s)
    (clean : s.past.all (fun f => f.action.pairing.isNone) = true) :
    r.past.all (fun f => f.action.pairing.isNone) = true ∧
    ∃ fs, Schedule.Trace (SourceTableSemantics.Fires R t) fs r s ∧ fs.length = n := by
  induction path with
  | nil => exact ⟨clean,[],.nil,rfl⟩
  | @cons a b n c edge rest ih =>
    obtain ⟨f,edge⟩ := edge
    obtain ⟨before,fs,tail,len⟩ := ih clean
    have past : b.past = f :: a.past := by cases edge; rfl
    rw [past,List.all_cons,Bool.and_eq_true] at before
    refine ⟨before.2,f :: fs,.cons (SourceTableSemantics.of_justified edge ?_) tail,by simp [len]⟩
    intro bit paid
    simp [paid] at before

/-- This is a public prefix, not a prefix justified by a chosen fan oracle. -/
theorem repeated_public_prefix (R : SourceTableSemantics.Reader) :
    ∃ fs, Schedule.Trace (SourceTableSemantics.Fires R RepeatedSource.source)
      fs RepeatedTrace.initial RepeatedTrace.canonical ∧ fs.length = 8 := by
  have clean := RepeatedTrace.physical_betas.2.2
  rw [List.all_append,Bool.and_eq_true] at clean
  exact (unpaired (RepeatedTrace.canonical_reachable (fun _ _ _ => false)) clean.1).2

def repeatedKey := (ProducerBindingTransport.key RepeatedTrace.canonical 28 15).get (by decide +kernel)

theorem repeated_named : ProducerBindingTransport.key RepeatedTrace.canonical 28 15 = some repeatedKey :=
  (Option.some_get _).symm

/-- Exact constructor shapes of the recovered producer interpretations. -/
theorem repeated_origin_shapes :
    (match FrozenSocketOrigins.locate RepeatedTrace.canonical.initialNet repeatedKey.1 with
      | some (.front (.node .lam _) 0 _) => true | _ => false) = true ∧
    (match FrozenSocketOrigins.locate RepeatedTrace.canonical.initialNet repeatedKey.2 with
      | some (.object (.splitter _)) => true | _ => false) = true := by
  exact ⟨rfl,rfl⟩

/-- This real initial splitter is not a negative LAM-body front, so the
APP/LAM return branch has no focus at the existing first COMM candidate. -/
theorem repeated_not_return : MultiOwnerBodyReturn.fromKey RepeatedSource.source
    RepeatedTrace.canonical.initialNet repeatedKey = none := by rfl

theorem repeated_live : ActiveAt nativeSignature RepeatedTrace.canonical.net 28 15 .dupPos .dupNeg :=
  RepeatedTrace.simultaneous_meetings.1

end S8S10.PortOrigin.BodyReturnExistingSites
