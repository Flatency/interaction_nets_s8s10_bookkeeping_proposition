import S8S10.CheckedNativeContacts
import S8S10.FinitePortCompletion
import S8S10.ProducerGroupedFanRepair

namespace S8S10.PortOrigin.CompletedGroupedExample

open ProducerGroupedFanGap (source seed g closed answer)
open ProducerGroupedFanRepair (fullName donor groups sourcePins contacts halt)
open FinitePortCompletion (reports supplement)
open CompleteKeyReference (reader)
open SourceTableSemantics (Justifies Fires)
open Schedule (MaximalRun Unlabelled)
open CompleteKeyDecisions (Selects)

set_option maxRecDepth 100000

/-- A single source step exhausts every alternative legal window here. For
    five contacts the old first row is absent on the whole finite tree. -/
theorem extensions (i : Fin 6) (later : i ≠ 0) :
    supplement source g (fullName i) 1 false = some (sourcePins i) := by
  obtain ⟨missing,off,noArm⟩ := ProducerGroupedFanRepair.later_gap i later
  have absent {ps s} (ran : FiniteSourceHistory.run (FiniteSourceHistory.initial source) ps = some s) :
      FinitePortCompletion.absent source g (fullName i) false ps s = true := by
    simp [FinitePortCompletion.absent,FinitePortCompletion.row,noArm ran,off]
  let start := FiniteSourceHistory.initial source
  let child := (FiniteSourceHistory.step start []).get (by decide +kernel)
  have fire : FiniteSourceHistory.step start [] = some child := (Option.some_get _).symm
  have ran : FiniteSourceHistory.run start [[]] = some child := by simp [FiniteSourceHistory.run,fire]
  have cuts : FiniteSourceHistory.redexAddresses start = [[]] := by decide +kernel
  have done_ : (FiniteSourceHistory.redexAddresses child).isEmpty = true := by decide +kernel
  have root : FinitePortCompletion.absent source g (fullName i) false [] start = true := absent (ps := []) rfl
  have scan : FinitePortCompletion.check (FinitePortCompletion.absent source g (fullName i) false) []
      (FiniteSourceHistory.initial source) 1 = true := by
    change FinitePortCompletion.check _ [] start 1 = true
    simp [FinitePortCompletion.check,root,cuts,fire,absent ran,done_]
  simp only [supplement,missing,Option.isNone_none,Bool.true_and,scan,if_true]
  exact (Option.some_get _).symm

theorem six_choices (i : Fin 6) :
    Selects reports source g (fullName i) b ↔ (donor i).answer = b := by
  obtain ⟨window,bit⟩ := ProducerGroupedFanRepair.source_window i
  by_cases first : i = 0
  · subst i
    obtain ⟨xs,w,existing,total⟩ := (ProducerGroupedFanRepair.complete_iff 0).mpr rfl
    have same : Selects reports source g (fullName 0) b ↔
        Selects GroupedProducerReports.reports source g (fullName 0) b :=
      exists_congr (fun _ => exists_congr (fun _ => and_congr_left fun _ => FinitePortCompletion.retained closed existing total))
    obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix FrontCopyFanHistory.compareRequests 20 seed
    have init_ : ProducerGroupedFanGap.state.initialNet = g := RefState.initialNet_of_steps pre
    have named := ProducerGroupedFanGap.at_name
    have aligned := ProducerGroupedFanRepair.first_choice (b := b) init_ named
    rw [CompleteKeyDecisions.at_key named,init_] at aligned
    rw [same,ProducerGroupedFanRepair.first_name,aligned]
    have choice : BindingChoice.select groups.cells = some false := by decide +kernel
    rw [ProducerGroupedFanRepair.same_first_pins] at bit
    rw [Option.some.inj (bit.symm.trans choice)]
    exact eq_comm
  · rw [FinitePortCompletion.decision_iff closed (extensions i first)]
    have seen := SourceSocketPins.witnessed (pre := []) (cut := []) window
    exact ⟨fun h => Option.some.inj (bit.symm.trans h.2),fun e => ⟨⟨[[]],seen⟩,e ▸ bit⟩⟩

private theorem native : Schedule.Trace (RefFire FrontCopyFanHistory.compareRequests) halt.past.reverse seed halt :=
  LocalTerminalDriver.frames
  (show ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 65 seed = some halt from (Option.some_get _).symm)

private theorem index_member {xs : List α} {n : Nat} (size : xs.length = n) (mem : c ∈ xs) :
    ∃ i : Fin n, xs.get (i.cast size.symm) = c := by
  obtain ⟨j,eq⟩ := List.mem_iff_get.mp mem
  exact ⟨j.cast size,eq⟩

private theorem indexed (mem : c ∈ contacts) : ∃ i : Fin 6, donor i = c := by
  unfold donor
  exact index_member ProducerGroupedFanRepair.six mem

attribute [local irreducible] ProducerGroupedFanRepair.halt ProducerGroupedFanRepair.donor
  ProducerGroupedFanRepair.fullName

theorem certified :
    CompleteKeySpecification.Halt reports allLAPP source halt.past.reverse halt ∧
      CompleteKeyTraceCoverage.Checked reports allLAPP source halt.past.reverse := by
  have pair := CheckedNativeContacts.certify (D := reports) native (by
    intro c mem b
    change c ∈ contacts at mem
    obtain ⟨i,rfl⟩ := indexed mem
    obtain ⟨_,prior⟩ := TraceSourceJoin.reached (seed := seed) .nil native _ mem
    rw [CompleteKeyDecisions.at_key (ProducerGroupedFanRepair.donor_name i),RefState.initialNet_of_steps prior]
    exact six_choices i)
  exact ⟨⟨pair.1,ProducerGroupedFanRepair.independent_halt.2⟩,pair.2⟩

/-- All schedules, including those that expose a later waiting pair early,
    have the same charged halt and the source normal form at the root. -/
theorem result (sched : MaximalRun (Unlabelled (Fires (reader reports) source)) seed out) :
    ∃ u, out = some (38,u) ∧
      Readback.graphRoot? (graphOf u.net) = some answer ∧ source.NormalFormOf answer := by
  obtain ⟨u,eq,_,net⟩ := SourceTraceMeetings.schedules closed certified.1
    ((SourceTraceDecisions.checks certified.1.1).mp certified.2) sched
  have root : Readback.graphRoot? (graphOf halt.net) = some answer := by decide +kernel
  have len : halt.past.reverse.length = 38 := by decide +kernel
  exact ⟨u,len ▸ eq,net.symm ▸ root,ProducerGroupedFanGap.source_normal⟩

end S8S10.PortOrigin.CompletedGroupedExample
