import S8S10.DiscardedScheduleProjection
import S8S10.DiscardedArgumentReference

namespace S8S10.PortOrigin.DiscardedHaltSpectrum

open Schedule (Trace Terminal)
open DiscardedSourceHistories (program)
open DiscardedArgumentReference (overhead closed)
open LampingReferenceTraces (AnyFire)
open FrozenHeadBeta (rotationEvent betaEvent initial afterBeta)
open FrozenResidualTransfer (observation)

/-- Whole terminal net up to presentation and exact work, over all raw fan
    choices and all native schedules of a conservative translation. -/
def Ends (t : Term) (work : Nat) (g : Graph Tag) : Prop :=
  ∃ fs z, Trace AnyFire fs (refInit allLAPP t) z ∧ NoActivePair nativeSignature z.net ∧
    fs.length = work ∧ graphOf z.net = g

theorem suffix_of_halt (cb : b.Closed) (ca : a.Closed)
    (path : Trace (RefFire o) fs (initial b a) z) (stop : Terminal (RefStep o) z) :
    ∃ tail, fs = rotationEvent b a :: betaEvent b a :: tail ∧ Trace (RefFire o) tail (afterBeta b a) z := by
  obtain ⟨one,two⟩ := FrozenHeadSchedule.reference o (closed cb ca)
  rcases (one.trace two).mp path with ⟨_,rfl⟩ | ⟨_,rfl⟩ | tail
  · exact (stop _ ⟨_,(one _ _).mpr ⟨rfl,rfl⟩⟩).elim
  · exact (stop _ ⟨_,(two _ _).mpr ⟨rfl,rfl⟩⟩).elim
  · exact tail

/-- Even if garbage collection interleaves with fan decisions in the body,
    each terminal whole graph is exactly one terminal body graph. Conversely
    every raw body outcome is attainable with the same additive overhead. -/
theorem ends_iff (cb : b.Closed) (ca : a.Closed) (work : Nat) (g : Graph Tag) :
    Ends (program b a) work g ↔ ∃ n, work = overhead a + n ∧ Ends b n g := by
  constructor
  · rintro ⟨fs,z,raw,stop,rfl,rfl⟩
    obtain ⟨o,path⟩ := FiniteNativeReplay.raw_iff.mp raw
    have term := (ref_terminal_iff o z).mpr stop
    obtain ⟨tail,rfl,rest⟩ := suffix_of_halt cb ca path term
    obtain ⟨v,_,paid,bodyStop,graph⟩ := DiscardedScheduleProjection.halt cb ca rest term
    refine ⟨v.bodyFrames.length,?_,v.bodyFrames,v.body,LampingReferenceTraces.forget v.bodyTrace,
      (ref_terminal_iff _ _).mp bodyStop,rfl,graph.symm⟩
    have netCost := FrozenGarbage.source_cost ca
    have total := v.totalLength
    simp only [List.length_cons,overhead]
    omega
  · rintro ⟨n,rfl,fs,u,body,stop,rfl,rfl⟩
    obtain ⟨pre,suffix,z,run,paid,events,g⟩ := DiscardedArgumentReference.native cb ca body
    obtain ⟨_,tr⟩ := FiniteNativeReplay.raw_iff.mp run
    obtain ⟨_,btr⟩ := FiniteNativeReplay.raw_iff.mp body
    have wf := FixedReference.wellFormed_trace (compileRoot_wellFormed _ _ (closed cb ca)) tr
    have bwf := FixedReference.wellFormed_trace (compileRoot_wellFormed _ _ cb) btr
    have len : suffix.length = fs.length := by simpa using congrArg List.length events
    exact ⟨_,z,run,DiscardedNativeSuffix.stopped bwf wf g.symm stop,by simp [paid,len],g⟩

end S8S10.PortOrigin.DiscardedHaltSpectrum
