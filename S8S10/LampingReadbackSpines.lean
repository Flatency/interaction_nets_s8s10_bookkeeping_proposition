import S8S10.LampingReadbackConstruction
import S8S10.IdentitySpineComposition

namespace S8S10.PortOrigin.LampingReadbackConstruction

open MixedUnreadable (normalForm eagerFinish)

open IdentitySpineComposition (actions operandPlacement)
open IdentitySpineDriver (spine)

private theorem eager_placement (n : Nat) :
    operandPlacement n MixedUnreadable.eager = MixedUnreadable.eager ∧ (actions n MixedUnreadable.eager).length = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    refine ⟨ih.1,?_⟩
    change ([actionOf .lam .app false] ++ actions n MixedUnreadable.eager).length = n+1
    simp [ih.2]

private theorem ordinary_fixed {r : RefState} {wf : FixedReference.WF r}
    (path : Schedule.Trace OrdinaryPrefixFanWords.Edge xs (FixedReference.state r wf) target)
    (off : OrdinaryPrefixFanWords.Ordinary xs) :
    Schedule.Trace (FixedReference.Step false) xs (FixedReference.state r wf) target := by
  obtain ⟨_,fs,u,pre,labels,graph⟩ := OrdinaryPrefixFanWords.replay path
  have fixed := FixedReference.switch_trace pre (fun f h => off _ (labels ▸ List.mem_map_of_mem (f := Frame.action) h))
    (FixedReference.oracle false)
  have eq : FixedReference.state u (FixedReference.wellFormed_trace wf fixed) = target := Subtype.ext graph
  simpa only [eq,labels] using FixedReference.project_trace wf fixed

attribute [local irreducible] MixedUnreadable.eagerFinish MixedUnreadable.source MixedUnreadable.normalForm read

/-- For any number of outer identity applications, every maximal native
schedule of this eager compilation terminates. Its shared physical root
rejects every ordinary syntax reading and the translated AG net reads it. -/
theorem mixed_spines (n : Nat)
    (maximal : Schedule.MaximalRun (RefStep o) (refInit MixedUnreadable.eager (spine n MixedUnreadable.source)) out) :
    ∃ z, out = some (n+11,z) ∧ (∀ w, ¬ ReadsRoot z.net w) ∧
      read (plain (graphOf z.net)) 40 = some (LampingProjection.encode MixedUnreadable.normalForm) ∧
      AddressLampingPaths.Certificate (spine n MixedUnreadable.source) (atAddress (read (plain (graphOf z.net)) 40)) := by
  let A := MixedUnreadable.eager
  let t := MixedUnreadable.source
  have ct := MixedUnreadable.closed
  have cn := IdentitySpineDriver.closed ct n
  let wf := compileRoot_wellFormed A (spine n t) cn
  have peel := ordinary_fixed (r := refInit A (spine n t)) (wf := wf)
    (IdentitySpineComposition.peel n A ct) (IdentitySpineComposition.ordinary n A)
  rw [(eager_placement n).1] at peel
  have known := MixedUnreadable.eager_complete (FixedReference.oracle false)
  obtain ⟨fs,base,baseLen⟩ := known.run.labels
  have off : ∀ f ∈ fs, f.action.pairing = none := by
    intro f member
    apply known.noFans
    rw [FixedReference.past_of_trace base]
    exact List.mem_append_left _ (List.mem_reverse.mpr member)
  have wfBase := compileRoot_wellFormed A t ct
  have whole := peel.append (FixedReference.project_trace wfBase base)
  have ends := (FixedReference.terminal_iff (FixedReference.wellFormed_trace wfBase base) false).mpr known.terminal
  obtain ⟨frames,last,run,labels,graph⟩ := FixedReference.replay_trace wf whole
  have endEq : FixedReference.state last (FixedReference.wellFormed_trace wf run) =
      FixedReference.state eagerFinish (FixedReference.wellFormed_trace wfBase base) := Subtype.ext graph
  have stop := (FixedReference.terminal_iff (FixedReference.wellFormed_trace wf run) false).mp (endEq.symm ▸ ends)
  have allOff : ∀ f ∈ frames, f.action.pairing = none := by
    intro f member
    rcases List.mem_append.mp (labels ▸ List.mem_map_of_mem (f := Frame.action) member) with head | tail
    · exact IdentitySpineComposition.ordinary n A _ head
    · obtain ⟨b,mem,act⟩ := List.mem_map.mp tail
      exact act ▸ off b mem
  obtain ⟨z,_,outcome,_,same,_⟩ := FanFreeDescent.maximal wf run stop allOff maximal
  have count : frames.length = n+11 := by
    simpa only [A,List.length_map,List.length_append,(eager_placement n).2,baseLen] using congrArg List.length labels
  have bare : graphOf z.net = graphOf eagerFinish.net := same.trans graph
  have value : read (plain (graphOf z.net)) 40 = some (LampingProjection.encode normalForm) := by
    rw [bare]
    exact mixed_read true
  have absent (w : Term) (seen : ReadsRoot z.net w) : False := by
    apply known.noRead w
    change GraphReadsRoot (graphOf eagerFinish.net) w
    rw [← bare]
    exact seen
  refine ⟨z,count ▸ outcome,absent,value,?_⟩
  rw [value]
  apply (AddressLampingPaths.certificate_iff cn).mpr
  refine ⟨normalForm,?_,(IdentitySpineComposition.source_nf n).mpr MixedUnreadable.source_nf⟩
  exact (AddressReadback.fits_iff _ _).mpr (fun p sub found => by simp [atAddress,found])

end S8S10.PortOrigin.LampingReadbackConstruction
