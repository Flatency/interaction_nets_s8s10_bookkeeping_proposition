import S8S10.DemandSkeletonTransport
import S8S10.DemandTransparentTerminal
import S8S10.AmbientCopySpec

namespace S8S10.NormalInputReadback

open Schedule (Steps Terminal MaximalRun)
open PortOrigin
open PortOrigin.FrontCopyFanHistory (compareRequests)
open ConservativeCopyBound (normalActions normal_actions normal_steps normal_finish)

theorem preserves (a : Action) (mem : a ∈ normalActions) :
    AffineAdminPatch.shapePreserving a.positive a.negative = true := by
  exact (show ∀ x ∈ normalActions, AffineAdminPatch.shapePreserving x.positive x.negative = true by decide) a mem

/-- At every intermediate state, following demand cells transparently
    recovers precisely the original closed normal term. -/
theorem prefix_iff (closed : t.Closed) (normal : t.normal = true)
    (run : Steps (RefStep o) n (refInit A t) r) :
    DemandTransparentRead.ReadsRoot r.net v ↔ t = v := by
  obtain ⟨_,path,_⟩ := run.labels
  have same := DemandSkeletonTransport.read_iff (v := v) path (compileRoot_wellFormed A t closed)
    (fun f mem => preserves _ (normal_actions closed normal path f mem))
  exact same.symm.trans (DemandTransparentRead.compile_iff A closed v)

theorem terminal_iff (closed : t.Closed) (normal : t.normal = true)
    (run : Steps (RefStep o) n (refInit A t) r) (stop : Terminal (RefStep o) r) :
    ReadsRoot r.net v ↔ t = v :=
  (DemandTransparentTerminal.terminal_iff closed run stop).symm.trans (prefix_iff closed normal run)

theorem reference_iff (closed : t.Closed) (normal : t.normal = true)
    (run : Steps (RefStep o) n (refInit A t) r) (stop : Terminal (RefStep o) r) :
    AmbientCopySpec.reference.denotes r v ↔ t = v :=
  AmbientCopySpec.of_ordinary ((terminal_iff closed normal run stop).mpr rfl)

/-- Every maximal physical schedule has the same terminal and length, with
    exact ordinary readback even for a binder with many occurrences. -/
theorem all_schedules (closed : t.Closed) (normal : t.normal = true) (A : Placement) :
    ∃ n ≤ 6 * (compileRoot A t).nodes.length, ∃ h,
      Steps (RunStep FrontCopyMachine.implementation) n (start FrontCopyMachine.implementation A t closed) h ∧
      Terminal (RunStep FrontCopyMachine.implementation) h ∧
      (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
        (start FrontCopyMachine.implementation A t closed) out → out = some (n,h)) ∧
      ∀ v, AmbientCopySpec.physical h.val v ↔ t = v := by
  obtain ⟨r,done_⟩ := normal_finish closed normal A compareRequests
  obtain ⟨⟨n,bound,path⟩,halt⟩ := ReferenceDriver.sound done_
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨h,steps,rel⟩ := sim.replay_length (fun e => FrontCopyMachine.commit_visible e) (sim.initial A t closed) path
  have stop := sim.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel halt
  exact ⟨n,bound,h,steps,stop,fun _ => Schedule.maximalOutcome sim.diamond steps stop,
    fun v => (sim.observe rel stop v).trans (reference_iff closed normal path halt)⟩

private theorem redex_of_non_normal {t : Term} (non : t.normal ≠ true) : ∃ u, t.Beta u := by
  cases found : t.nextBeta with
  | none => exact False.elim (non ((Term.nextBeta_none_iff _).mp found))
  | some u => exact ⟨u,Term.nextBeta_sound found⟩

/-- Outside the finite source observations, only a reducible, non-affine
    source can contribute an outstanding fan question. -/
theorem outside_iff (remaining : Paired) (o : Oracle) :
    SourceOracleCompletion.Outside remaining o ↔
      ∀ {A t k r p n}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) →
        Steps (RefStep o) k (refInit A t) r → HistoryOracle.LiveFan r p n →
        HistoryOracle.locate r p n = none → (o r p n = true ↔ remaining r p n) := by
  constructor
  · intro all _ _ _ _ _ _ closed _ _ path live absent
    exact all closed path live absent
  · intro rest A t k r p n closed path live absent
    have non : t.normal ≠ true := fun normal =>
      (ConservativeCopyBound.normal_node_tags closed normal path live.2.1).2.1 rfl
    have nonaff : ¬ t.Affine := by
      intro aff
      obtain ⟨fs,trace,_⟩ := path.labels
      have free := (FanFree.trace (aff.fanFree A) trace).1
      exact (free _ _ live.2.1).1 rfl
    exact rest closed nonaff (redex_of_non_normal non) path live absent

/-- For this candidate and its ambient reader the outstanding conversion
    test is confined to inputs with a source beta redex, for every marking. -/
theorem meets_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (outside : SourceOracleCompletion.Outside remaining compareRequests) :
    MeetsSpec (SourceOracleCompletion.meaning remaining) (SourceOracleCompletion.oracle provide remaining)
        FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
        (fun _ u => u) AmbientCopySpec.reference ↔
      (∀ {A t k r}, t.Closed → (∃ u, t.Beta u) →
        ReferenceDriver.finish? compareRequests k (refInit A t) = some r →
        ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t : Term}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) → (∃ v, t.NormalFormOf v) →
        FrontCopyFanRefinement.BoundedCopies allLAPP t) := by
  rw [AmbientCopySpec.meets_iff provide outside]
  apply and_congr_left
  intro _
  constructor
  · intro all _ _ _ _ ct _ halt
    exact all ct halt
  · intro rest A t k r ct halt
    by_cases normal : t.normal = true
    · obtain ⟨⟨_,_,run⟩,stop⟩ := ReferenceDriver.sound halt
      exact ⟨t,(reference_iff ct normal run stop).mpr rfl,rfl⟩
    · exact rest ct (redex_of_non_normal normal) halt

end S8S10.NormalInputReadback
