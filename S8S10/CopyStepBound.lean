import S8S10.AffinePotential
import S8S10.CompiledDemandPhase
import S8S10.AffineCompilation
import S8S10.FanFreeReduction
import S8S10.FrontCopyFanRefinement

namespace S8S10

open Schedule

theorem Term.Affine.fanFree (aff : t.Affine) (A : Placement) : FanFree (compileRoot A t) := by
  intro i a mem
  obtain ⟨neg,pos⟩ := aff.compileRoot_no_fans A i
  exact ⟨fun eq => pos (eq ▸ mem),fun eq => neg (eq ▸ mem)⟩

namespace AffinePotential

/-- Count only the native firings that can raise potential. In particular
    an ANN and a demand crossing a fan both contribute zero. -/
def copies (actions : List Action) : Nat := actions.countP copiesSyntaxOrComm

theorem along (path : Trace (RefFire o) fs r u) (c : DemandPhase.Coloring r.net)
    (ids : (r.net.nodes.map Prod.fst).Nodup) (slots : ReachableSlots.Declared r.net) :
    ∃ d : DemandPhase.Coloring u.net,
      potential d + fs.length ≤ potential c + 11 * copies (fs.map Frame.action) := by
  induction path with
  | nil => exact ⟨c,by simp [copies]⟩
  | cons fire _ ih =>
    obtain ⟨d,one⟩ := fire_charge fire c ids slots
    obtain ⟨last,rest⟩ := ih d (ReachableNodeIds.ref_prefix (.cons ⟨_,fire⟩ .nil) ids)
      (ReachableSlots.fire fire slots)
    refine ⟨last,?_⟩
    simp only [List.length_cons,List.map_cons,copies,List.countP_cons] at rest ⊢
    unfold fanCharge at one
    split at one <;> simp_all <;> omega

theorem compiled_prefix (closed : t.Closed) (path : Trace (RefFire o) fs (refInit A t) r) :
    fs.length ≤ 6 * (compileRoot A t).nodes.length + 11 * copies (fs.map Frame.action) := by
  obtain ⟨c⟩ := DemandPhase.compiled A closed
  have wf := compileRoot_wellFormed A t closed
  obtain ⟨d,ineq⟩ := along path c (ReachableNodeIds.of_wellFormed wf) (ReachableSlots.of_wf wf)
  have init := potential_le c
  omega

theorem affine_no_copies (free : FanFree r.net) (path : Trace (RefFire o) fs r u) :
    copies (fs.map Frame.action) = 0 := by
  induction path with
  | nil => rfl
  | cons step _ ih =>
    have rest := ih (FanFree.fire free step).1
    cases step with
    | fire live rule =>
      have left := (free _ _ live.2.1).1
      have right := (free _ _ live.2.2.1).2
      simpa [copies,frameOf,actionOf,copiesSyntaxOrComm,left,right,List.countP_cons] using rest

theorem affine_steps (closed : t.Closed) (aff : t.Affine) (path : Steps (RefStep o) k (refInit A t) r) :
    k ≤ 6 * (compileRoot A t).nodes.length := by
  obtain ⟨fs,trace,len⟩ := path.labels
  simpa [affine_no_copies (aff.fanFree A) trace,len] using compiled_prefix closed trace

/-- An infinite reference run must perform unboundedly many of the charged
    copy operations. This is independent of the oracle, fairness and NF. -/
theorem infinite_unbounded_copies (closed : t.Closed) (run : InfiniteRun (RefStep o) (refInit A t)) (b : Nat) :
    ∃ fs r, Trace (RefFire o) fs (refInit A t) r ∧ b < copies (fs.map Frame.action) := by
  obtain ⟨r,path⟩ := run.prefixOfLength (6 * (compileRoot A t).nodes.length + 11 * b + 1)
  obtain ⟨fs,trace,len⟩ := path.labels
  have bound := compiled_prefix closed trace
  exact ⟨fs,r,trace,by omega⟩

/-- Count actual committed actions of the local machine, including
    firings in disconnected components. Each physical step is visible. -/
theorem physical_prefix (closed : t.Closed) (path : Trace (LiveFire PortOrigin.FrontCopyMachine.implementation) cs
    (start PortOrigin.FrontCopyMachine.implementation A t closed) g) :
    cs.length ≤ 6 * (compileRoot A t).nodes.length + 11 * copies (cs.filterMap Charge.commit) := by
  let sim := PortOrigin.FrontCopyFanRefinement.refinement
  obtain ⟨fs,r,tr,paid,_⟩ := sim.project (sim.initial A t closed) path
  have len := congrArg List.length paid
  rw [Refinement.visible_length (B := PortOrigin.FrontCopyMachine.implementation)
    (fun e => PortOrigin.FrontCopyMachine.commit_visible e) path,List.length_map] at len
  simpa only [paid,len] using (show fs.length ≤ _ from compiled_prefix closed tr)

end AffinePotential
end S8S10
