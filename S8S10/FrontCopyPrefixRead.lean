import S8S10.FrontCopyFanRefinement

namespace S8S10.PortOrigin.FrontCopyPrefixRead

open FrontCopyMachine (machine)
open FrontCopyFanHistory (compareRequests)

open GroupedReferenceProjection (charge)
open Schedule (Steps Trace)

/-- Lift the given finite quotient schedule, starting from the specified native
    history. Every physical charge comes from its matching native frame;
    the lifted endpoint has the same bounded reads and retained-root meaning. -/
theorem lift (closed : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (physical : Trace (Fire machine) cs (graphOf (FrontCopyReplay.decode r)) target) :
    ∃ fs u, Trace (RefFire compareRequests) fs r u ∧ cs = fs.map charge ∧
      graphOf (FrontCopyReplay.decode u) = target ∧
      (∀ fuel, FrontCopyTerminal.atFuel u fuel = GroupedKeyedObservation.atFuel target fuel) ∧
      (∀ v, FrontCopyTerminal.fanObservation.denotes u v ↔ RetainedRoot.physical target v) := by
  have go {g h ds} (run : Trace (Fire machine) ds g h) :
      ∀ {s l}, Steps (RefStep compareRequests) l (refInit A t) s → graphOf (FrontCopyReplay.decode s) = g →
        ∃ fs u, Trace (RefFire compareRequests) fs s u ∧ ds = fs.map charge ∧
          graphOf (FrontCopyReplay.decode u) = h ∧
          (∀ fuel, FrontCopyTerminal.atFuel u fuel = GroupedKeyedObservation.atFuel h fuel) ∧
          (∀ v, FrontCopyTerminal.fanObservation.denotes u v ↔ RetainedRoot.physical h v) := by
    induction run with
    | nil =>
      intro s l start rep
      subst_vars
      exact ⟨[],s,.nil,rfl,rfl,FrontCopyTerminal.finite_read closed start,
        fun _ => FrontCopyTerminal.fan_read_iff closed start⟩
    | cons one _ ih =>
      intro s l start rep
      have wf : (FrontCopyReplay.decode s).WellFormed (cellSignature GroupedRequestMachine.Record Empty) [.neg] := by
        change (GroupedRequestMachine.decorate s.net _).wellFormedB _ _ = true
        rw [GroupedRequestMachine.decorate_wellFormed]
        exact reference_compiled_wellFormed closed start
      obtain ⟨f,next,edge,paid,after⟩ := FrontCopyReplay.physical_step wf (rep ▸ one)
      have native := (FrontCopyFanRefinement.fire_iff closed start).mpr edge
      obtain ⟨fs,u,path,cost,rest⟩ := ih (start.snoc ⟨f,native⟩) after
      exact ⟨f :: fs,u,.cons native path,by simp [paid,cost],rest⟩
  exact go physical pre rfl

end S8S10.PortOrigin.FrontCopyPrefixRead

