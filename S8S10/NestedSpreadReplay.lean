import S8S10.NestedSpreadSourceHistory
import S8S10.FrontCopyPrefixRead
import S8S10.FirstCommPhysicalPrefixes

namespace S8S10.PortOrigin.NestedSpreadReplay

open Schedule (Steps Trace)
open FrontCopyFanHistory (compareRequests)
open NestedSpreadRecognition (locate)
open NestedSpreadTable (query)
open GroupedReferenceProjection (charge)

def oracle (fallback : Oracle) : Oracle := fun r p n => (query r p n).getD (fallback r p n)

def Crosses (r : RefState) (p n : Nat) (d : Bool) (sourceOracle : Oracle → Oracle) : Prop :=
  ∃ f u, f.positiveId = p ∧ f.negativeId = n ∧ f.action = actionOf .dupPos .dupNeg d ∧
    Fire FrontCopyMachine.machine (graphOf (FrontCopyReplay.decode r)) (charge f) (graphOf (FrontCopyReplay.decode u)) ∧
    ∀ fallback {cs target}, Trace (Fire FrontCopyMachine.machine) cs (graphOf (FrontCopyReplay.decode u)) target →
      FirstCommPhysicalPrefixes.NoMeeting cs → ∃ fs v, Trace (RefFire (sourceOracle fallback)) (f :: fs) r v ∧
        cs = fs.map charge ∧ (∀ fuel, FrontCopyTerminal.atFuel v fuel = GroupedKeyedObservation.atFuel target fuel) ∧
        ∀ term, FrontCopyTerminal.fanObservation.denotes v term ↔ RetainedRoot.physical target term

/-- Fix the physical patch and its successor before choosing the source
    fallback or the scheduler's continuation. No later fan choice is needed
    on a quiet interval, including the empty interval at the crossing. -/
theorem cross_of_answer (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (live : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) (bit : compareRequests r p n = d)
    (agree : ∀ fallback, sourceOracle fallback r p n = d) : Crosses r p n d sourceOracle := by
  obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl (compareRequests r p n))
  have edge := RefFire.fire (oracle := compareRequests) live rule
  obtain ⟨_,run,_⟩ := pre.labels
  obtain ⟨_,g,_,_,rel⟩ := FrontCopyFanRefinement.refinement.replayTrace run
    (FrontCopyFanRefinement.refinement.initial A _ ct)
  have fire := FrontCopyReplay.native_step ((FrontCopyFanRefinement.fire_iff ct pre).mp edge)
    (FrontCopyAvailability.enabled_total g _ rel.1.2)
  refine ⟨_,_,rfl,rfl,congrArg (actionOf .dupPos .dupNeg) bit,fire,?_⟩
  intro fallback cs target physical quiet
  have choice := (agree fallback).trans bit.symm
  have crossing := RefFire.fire (oracle := sourceOracle fallback) live (choice.symm ▸ rule)
  obtain ⟨fs,v,tail,paid,_,fuel,root⟩ := FrontCopyPrefixRead.lift ct (pre.snoc ⟨_,edge⟩) physical
  have noPair (f) (hf : f ∈ fs) : f.action.pairing = none :=
    quiet (charge f) (paid ▸ List.mem_map_of_mem (f := charge) hf)
  refine ⟨fs,v,.cons ?_ (FixedReference.switch_trace tail noPair (sourceOracle fallback)),paid,fuel,root⟩
  simpa only [frameOf,choice] using crossing

theorem cross (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (hit : locate r p n = some m) : Crosses r p n true oracle := by
  obtain ⟨live,bit,_⟩ := NestedSpreadTable.physical ct pre hit
  exact cross_of_answer ct pre live bit (fun _ => by simp [oracle,NestedSpreadTable.answer ct pre hit])

end S8S10.PortOrigin.NestedSpreadReplay
