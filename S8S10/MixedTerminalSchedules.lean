import S8S10.MixedUnreadable
import S8S10.FanFreeDescent
import S8S10.ReferenceSchedule

namespace S8S10.MixedUnreadable

private theorem clean_trace (witness : Failure (FixedReference.oracle false) A n r) :
    ∃ fs, Schedule.Trace (RefFire (FixedReference.oracle false)) fs (refInit A source) r ∧
      fs.length = n ∧ ∀ f ∈ fs, f.action.pairing = none := by
  obtain ⟨fs,trace,count⟩ := witness.run.labels
  have log : r.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace trace
  exact ⟨fs,trace,count,fun f mem => witness.noFans f (log ▸ List.mem_reverse.mpr mem)⟩

/-- Neither scheduling nor a history-sensitive oracle can expose a fan
    decision to repair a reachable unreadable terminal of this kind. -/
theorem Failure.no_exposed (witness : Failure (FixedReference.oracle false) A n r)
    (pre : Schedule.Steps (RefStep o) k (refInit A source) u) :
    ∀ i j, ¬ ActiveAt nativeSignature u.net i j .dupPos .dupNeg := by
  obtain ⟨fs,trace,_,off⟩ := clean_trace witness
  obtain ⟨_,path,_⟩ := pre.labels
  exact (FanFreeDescent.no_exposed (s := refInit A source) (bit := false)
    (compileRoot_wellFormed A source closed) trace witness.terminal off path).2.2

theorem Failure.maximal (witness : Failure (FixedReference.oracle false) A n r)
    (run : Schedule.MaximalRun (RefStep o) (refInit A source) outcome) :
    ∃ u, outcome = some (n,u) ∧ graphOf u.net = graphOf r.net ∧ ∀ v, ¬ ReadsRoot u.net v := by
  obtain ⟨fs,trace,count,off⟩ := clean_trace witness
  obtain ⟨u,_,endEq,_,graph,_⟩ := FanFreeDescent.maximal (s := refInit A source) (bit := false)
    (compileRoot_wellFormed A source closed)
    trace witness.terminal off run
  refine ⟨u,count ▸ endEq,graph,?_⟩
  intro v read
  exact witness.noRead v (show GraphReadsRoot (graphOf r.net) v from graph ▸
    (show GraphReadsRoot (graphOf u.net) v from read))

theorem mixed_maximal (run : Schedule.MaximalRun (RefStep o) (refInit placement source) outcome) :
    ∃ u, outcome = some (13,u) ∧ graphOf u.net = graphOf finish.net ∧ ∀ v, ¬ ReadsRoot u.net v :=
  (complete (FixedReference.oracle false)).maximal run

theorem eager_maximal (run : Schedule.MaximalRun (RefStep o) (refInit eager source) outcome) :
    ∃ u, outcome = some (11,u) ∧ graphOf u.net = graphOf eagerFinish.net ∧ ∀ v, ¬ ReadsRoot u.net v :=
  (eager_complete (FixedReference.oracle false)).maximal run

/-- The same term does have a complete all-LAPP run, using ANN at its one
    fan crossing; the original syntax observer then reads the source NF. -/
theorem frozen_success :
    ∃ r, Schedule.Steps (RefStep (FixedReference.oracle true)) 17 (refInit allLAPP source) r ∧
      Schedule.Terminal (RefStep (FixedReference.oracle true)) r ∧ ReadsRoot r.net normalForm ∧
      (r.past.filterMap (·.action.pairing)) = [true] := by
  let result := ReferenceSchedule.run (FixedReference.oracle true) 17 (refInit allLAPP source)
  have test : (result.bind (fun r => ReferenceCertificate.check r [[.body],[.body]])) = some normalForm ∧
      (result.map (fun r => r.past.filterMap (·.action.pairing))) = some [true] := by
    set_option maxRecDepth 100000 in constructor <;> decide +kernel
  obtain ⟨r,hit,cert⟩ := Option.bind_eq_some_iff.mp test.1
  have path := ReferenceSchedule.legal hit
  have spec := (ReferenceCertificate.exists_check_iff closed path).mp ⟨_,cert⟩
  exact ⟨r,path,spec.1,spec.2.1,by simpa [hit] using test.2⟩

end S8S10.MixedUnreadable
