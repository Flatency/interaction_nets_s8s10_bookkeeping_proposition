import S8S10.ErasingIdentityRank
import S8S10.ErasingIdentityCost
import S8S10.IdentityErasureTerminal

namespace S8S10.PortOrigin.FrozenDiscardIdentity

open ReferenceExamples (idTerm)
open ErasingIdentityPrefix (after source)
open Schedule (Trace Steps Terminal MaximalRun)
open FrontCopyMachine (implementation)
open FrontCopyFanHistory (compareRequests)
open FrozenGarbage (applications unusedBinders)

def cost (t : Term) := 6 + 3 * applications t + 2 * unusedBinders t

/-- For every closed discarded operand, the complete cost is predicted
    by its syntax. This counts head demand, beta, wave cancellation and
    disposal of the entire operand. The latter need not normalize. -/
theorem all_schedules (ct : t.Closed) :
    (source t).NormalFormOf idTerm ∧
    ∃ h, Steps (RunStep implementation) (cost t)
          (S8S10.start implementation allLAPP (source t) (ErasingIdentityPrefix.closed ct)) h ∧
      Terminal (RunStep implementation) h ∧
      (∀ v, AmbientCopySpec.physical h.val v ↔ v = idTerm) ∧
      (∀ out, MaximalRun (RunStep implementation)
        (S8S10.start implementation allLAPP (source t) (ErasingIdentityPrefix.closed ct)) out → out = some (cost t,h)) ∧
      ∀ {ds z}, Trace (LiveFire implementation) ds
        (S8S10.start implementation allLAPP (source t) (ErasingIdentityPrefix.closed ct)) z →
        Terminal (RunStep implementation) z →
        Cost.work (managerCount (implementation.initial allLAPP (source t))) ds = cost t := by
  have prefixRun : Steps (RefStep compareRequests) 4 (refInit allLAPP (source t)) (after t) :=
    (ErasingIdentityPrefix.trace compareRequests ct).steps
  have only := only_erasing ct
  have root := ErasingIdentityPrefix.root_ports ct
  have rank := ErasingIdentityRank.ranked ct
  have wf := reference_compiled_wellFormed (ErasingIdentityPrefix.closed ct) prefixRun
  obtain ⟨nf,m,u,suffix,halt,balance,⟨k,h,actual,ended,reads,all⟩,paid⟩ :=
    IdentityErasure.complete (ErasingIdentityPrefix.closed ct) prefixRun only root
  obtain ⟨fs,tr,_⟩ := suffix.labels
  have two := (IdentityErasure.terminal_cost wf only root rank tr halt).2.1
  rw [two,ErasingIdentityCost.after_wires ct] at balance
  have total : 4+m = cost t := by unfold cost; omega
  obtain ⟨cs,path,len⟩ := actual.labels
  have charge := paid path ended
  have no := FrontCopyMachine.no_managers
  change Cost.work (managerCount (implementation.initial allLAPP (source t))) cs = 4 + m at charge
  rw [no.1 allLAPP (source t) (ErasingIdentityPrefix.closed ct),no.work_eq_length path,len,total] at charge
  rw [charge] at actual all
  refine ⟨nf,h,actual,ended,?_,all,fun p e => (paid p e).trans total⟩
  intro v
  exact ⟨fun hit => AmbientCopySpec.unique hit reads,fun eq => eq ▸ reads⟩

private theorem replay {s z bs j} (ct : t.Closed) (path : Trace (RefFire o) bs s z)
    (prior : Steps (RefStep o) j (refInit allLAPP (source t)) s) (other : Oracle) :
    Trace (RefFire other) bs s z := by
  induction path generalizing j with
  | nil => exact .nil
  | cons one _ ih =>
    refine .cons (SourcePrefixReplay.switch_step one ?_) (ih (prior.snoc ⟨_,one⟩))
    intro b hit
    exact (no_fan ct prior (SourcePrefixReplay.fan_active one hit)).elim

/-- The exact native count holds on every reference schedule too,
    including every completion of every partial source lookup. -/
theorem reference_cost (ct : t.Closed)
    (tr : Trace (RefFire o) fs (refInit allLAPP (source t)) r) (stop : Terminal (RefStep o) r) :
    fs.length = cost t := by
  have native := replay ct tr .nil compareRequests
  have halt := (ref_terminal_iff compareRequests r).mpr ((ref_terminal_iff o r).mp stop)
  obtain ⟨_,_,_,_,_,all,_⟩ := all_schedules ct
  let sim := FrontCopyFanRefinement.refinement
  obtain ⟨h,actual,rel⟩ := sim.replay_length FrontCopyMachine.commit_visible
    (sim.initial allLAPP (source t) (ErasingIdentityPrefix.closed ct)) native.steps
  have eq := all _ (.finite actual (sim.coupled_halt FrontCopyMachine.commit_visible rel halt))
  exact (Prod.mk.inj (Option.some.inj eq)).1

/-- The same one-step source certificate verifies each actual terminal,
    even if different physical schedules erased the operand in different
    orders. Depth zero suffices for the retained-observation fallback. -/
theorem certificate (ct : t.Closed) (tr : Trace (RefFire o) fs (refInit allLAPP (source t)) r)
    (stop : Terminal (RefStep o) r) : AmbientResultCertificate.verify r 0 [[]] = some idTerm := by
  let oracle := FixedReference.oracle false
  have closed := ErasingIdentityPrefix.closed ct
  obtain ⟨_,u,_,halt,read,_,_,native⟩ := strict_result (fun _ _ _ _ _ _ => False) ct
  have graph := (FixedReference.same_terminal (compileRoot_wellFormed allLAPP _ closed)
    (replay ct tr .nil oracle) (replay ct native .nil oracle)
    ((ref_terminal_iff oracle r).mpr ((ref_terminal_iff o r).mp stop))
    ((ReferenceCertificate.stopped_iff oracle u).mp halt)).1
  have readAt : AmbientResultCertificate.readAt r 0 = some idTerm := by
    simp [AmbientResultCertificate.readAt,graph,(Readback.graphRoot_spec (graphOf u.net) idTerm).mp read]
  exact AmbientResultCertificate.verify_of_read closed tr.steps stop readAt (moves := [[]]) rfl rfl rfl

end S8S10.PortOrigin.FrozenDiscardIdentity
