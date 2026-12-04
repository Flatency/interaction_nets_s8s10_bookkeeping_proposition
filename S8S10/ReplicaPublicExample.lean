import S8S10.ReplicaPublic
import S8S10.ReplicaContactExample

namespace S8S10.PortOrigin.ReplicaPublicExample

open FrontCopyFanHistory (compareRequests)
open GroupedOperandExample (source closed)
open Schedule (Trace)

def atStep (k : Nat) := Nat.repeat (ReferenceDriver.tick compareRequests) k (refInit allLAPP source)

/-- The same crossing can be fired before or after the two waiting operand
    annihilations. Any delay leaving these principals live is allowed. -/
theorem crossing (late : Bool) (v : PublicPrefixReplay.Observers) (rem : Paired)
    (path : Trace (RefFire compareRequests) fs (ReplicaContactExample.state late) r)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (22,35)) :
    NestedSpreadReplay.Crosses r 22 35 false (fun _ => ReplicaPublic.reference v rem) := by
  obtain ⟨k,pre⟩ := ReplicaContactExample.reached late
  apply ReplicaPublic.delayed_cross v rem closed pre (ReplicaContactExample.exposure late).1 _ path skip
  cases late <;> decide +kernel

theorem operands (use : Bool) (v : PublicPrefixReplay.Observers) (rem : Paired)
    (path : Trace (RefFire compareRequests) fs (atStep 14) r)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (if use then 39 else 38,if use then 30 else 31)) :
    NestedSpreadReplay.Crosses r (if use then 39 else 38) (if use then 30 else 31) true
      (fun _ => ReplicaPublic.reference v rem) := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 14 (refInit allLAPP source)
  apply ReplicaPublic.delayed_cross v rem closed pre _ _ path skip
  · unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
    cases use <;> decide +kernel
  · cases use <;> decide +kernel

private def fixed : PublicPrefixReplay.Observers :=
  ⟨HistoryOracle.witness,fun _ => ⟨[],[]⟩,fun _ => ⟨[],[],[]⟩⟩

/-- Every fan frame in this actual prefix can be replayed from its source
    witnesses. The completion and the observer may be chosen afterwards. -/
theorem twenty :
    (atStep 20).past.length = 20 ∧
    (atStep 20).past.reverse.filterMap (fun f => f.action.pairing) = [false,true,true,false,true,true] ∧
    ∀ observers rem, Trace (RefFire (ReplicaPublic.reference observers rem)) (atStep 20).past.reverse
      (refInit allLAPP source) (atStep 20) := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 20 (refInit allLAPP source)
  obtain ⟨fs,run,_⟩ := pre.labels
  have hist : (atStep 20).past = fs.reverse ++ [] := FixedReference.past_of_trace run
  have path : Trace (RefFire compareRequests) (atStep 20).past.reverse (refInit allLAPP source) (atStep 20) := by
    simpa [hist] using run
  have ok : SourcePrefixReplay.accepts
      (SourcePrefixReplay.bounded (SourceWindowExtension.base ReplicaPublic.query fixed) 0) [] (atStep 20).past.reverse := by
    decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro v rem
  have replay := (SourceWindowExtension.replay_iff ReplicaPublic.sound fixed closed .nil path).mpr ⟨0,ok⟩ rem
  exact (PublicPrefixReplay.observer_trace fixed v
    (ForkChildReference.extend (ForkOperandReplay.extend (SourceWindowExtension.extend ReplicaPublic.query rem)))
    closed .nil path).mp replay

end S8S10.PortOrigin.ReplicaPublicExample
