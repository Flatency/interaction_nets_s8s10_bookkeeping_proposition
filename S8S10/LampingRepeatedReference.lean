import S8S10.LampingContactPrefixes
import S8S10.LampingPrefixMeaning

namespace S8S10.PortOrigin.LampingRepeatedReference

open Lamping
open RepeatedSource (source)
open RepeatedAllScheduleContacts (producer)
open RepeatedCoverageFrontier (closed)
open LampingPrefixObservation (AtContact stage Stage)
open LampingPrefixMeaning (Fits Certified meaning oracle answers_agree)
open LampingContactPrefixes.Repeated (graph)
open LampingPrefixSearch (audit requests)
open Schedule (Steps Trace Terminal)
open FrontCopyFanHistory (compareRequests)

private abbrev early (i : Fin 4) : Fin 6 := ⟨i.val,by omega⟩
private def start (i : Fin 4) := stage source graph (producer (early i)) []

private theorem start_resolves : ∀ i : Fin 4, ((start i).bind fun st =>
    BindingChoice.select (st.cells graph (producer (early i)))) = some (decide (i.val ≠ 0)) := by decide +kernel

private def allowed (key : ProducerBindingTransport.Key) (bit : Bool) (ps : List Lambda.Path) (_ : Development.Marked) :=
  (stage source graph key ps).all fun (st : Stage) => decide (Fits (st.cells graph key) bit)

private def needed (i : Fin 4) := (requests graph (producer (early i))).getD []

private theorem requests_defined : ∀ i : Fin 4, requests graph (producer (early i)) = some (needed i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem compatible : ∀ i : Fin 4, audit (needed i) (allowed (producer (early i)) (decide (i.val ≠ 0)))
    3 [] (FiniteSourceHistory.initial source) = true := by decide +kernel

theorem early_certified (i : Fin 4) (base : r.initialNet = graph)
    (named : ProducerBindingTransport.key r p n = some (producer (early i))) : Certified source r p n (decide (i.val ≠ 0)) := by
  obtain ⟨st,zero,single⟩ := Option.bind_eq_some_iff.mp (start_resolves i)
  constructor
  · exact ⟨_,_,⟨_,named,_,.nil _,st,.nil _,base ▸ zero,rfl,rfl⟩,base ▸ single⟩
  · rintro xs marks ⟨key,lookup,_,past,other,_,found,rfl,_⟩
    cases Option.some.inj (named.symm.trans lookup)
    rw [base] at found ⊢
    obtain ⟨ran,_,_,ev⟩ := LampingPrefixObservation.stage_inputs found
    have yes := LampingPrefixSearch.all_prefixes (requests_defined i) (compatible i) ran ev
    simpa [allowed,found] using yes

/-- A complete source prefix can locate the outer event while all four
    cells lack the earlier auxiliaries. The stronger all-tables selector
    is silent here. The original complete observation still fixes COMM. -/
theorem unresolved_crossing (base : r.initialNet = graph)
    (named : ProducerBindingTransport.key r p n = some (producer 0)) :
    (∃ marks, AtContact source r p n (fun _ _ => none) marks) ∧
      (∀ d, ¬ LampingPrefixObservation.Forces source r p n d) ∧ Certified source r p n false := by
  let cut := RepeatedSource.sharedInnerCut
  let init := FiniteSourceHistory.initial source
  let after_ := (FiniteSourceHistory.step init cut).get (by decide)
  have fire : FiniteSourceHistory.step init cut = some after_ := (Option.some_get _).symm
  have beta := LampingProjection.beta_at fire
  rw [FiniteSourceHistory.initial_erase] at beta
  let past := Lambda.ParallelHistory.single (Lambda.singleContraction beta)
  have comp : Lambda.CompleteDerivation past := .step (.nil _) (LampingProjection.initial_family beta)
  let found := stage source graph (producer 0) [cut.map LampingProjection.direction]
  let st := found.get (by decide +kernel)
  have zero : st.cells graph (producer 0) = fun _ _ => none := by funext i j; cases i <;> cases j <;> decide +kernel
  have seen : AtContact source r p n (fun _ _ => none) (st.parents r.initialNet (producer 0)) :=
    ⟨_,named,_,past,st,comp,base ▸ (Option.some_get _).symm,base ▸ zero,rfl⟩
  refine ⟨⟨_,seen⟩,fun d all => ?_,early_certified 0 base named⟩
  have h := all.2 _ _ seen
  cases d <;> contradiction

theorem reachable_unresolved_crossing :
    ∃ k r p n, Steps (RefStep compareRequests) k RepeatedTrace.initial r ∧ HistoryOracle.LiveFan r p n ∧
      (∃ marks, AtContact source r p n (fun _ _ => none) marks) ∧
      (∀ d, ¬ LampingPrefixObservation.Forces source r p n d) ∧ Certified source r p n false := by
  obtain ⟨k,pre⟩ := RepeatedAllScheduleContacts.donor_reached 0
  exact ⟨k,_,_,_,pre,RepeatedAllScheduleContacts.donor_live 0,
    unresolved_crossing (RefState.initialNet_of_steps pre) (RepeatedAllScheduleContacts.named_at 0)⟩

/-- This statement ranges over all enabled fan contacts on all native
    reference prefixes of this translation. The audit computes the source
    answer before comparing it with the realized native bit. -/
theorem coverage (pre : Steps (RefStep compareRequests) k RepeatedTrace.initial r) (live : HistoryOracle.LiveFan r p n) :
    Certified source r p n (compareRequests r p n) := by
  obtain ⟨i,named,located⟩ := RepeatedAllScheduleContacts.live_class pre live
  rw [RepeatedAllScheduleContacts.decision pre live located]
  have base : r.initialNet = graph := RefState.initialNet_of_steps pre
  by_cases before : i.val < 4
  · have eq : (i ≠ 0) ↔ (i.val ≠ 0) := not_congr (Fin.ext_iff ..)
    simpa only [eq] using early_certified ⟨i.val,before⟩ base named
  · have e : i = 4 ∨ i = 5 := by
      have lt := i.isLt
      have : i.val = 4 ∨ i.val = 5 := by omega
      exact this.imp Fin.ext Fin.ext
    obtain rfl | rfl := e
    · exact LampingPrefixMeaning.of_forces ((LampingContactPrefixes.Repeated.forces_ann (c := true) pre named).mpr rfl)
    · exact LampingPrefixMeaning.of_forces ((LampingContactPrefixes.Repeated.forces_ann (c := false) pre named).mpr rfl)

/-- Any interpretation on the remaining sites gives the same complete
    frame-labelled trace language, including every nonterminal prefix. -/
theorem traces (remaining : Paired) (pre : Steps (RefStep compareRequests) k RepeatedTrace.initial r) :
    Trace (RefFire (oracle remaining)) fs r u ↔ Trace (RefFire compareRequests) fs r u :=
  LampingPrefixMeaning.covered_traces closed remaining coverage pre

theorem steps (remaining : Paired) : Steps (RefStep (oracle remaining)) k RepeatedTrace.initial r ↔
    Steps (RefStep compareRequests) k RepeatedTrace.initial r := by
  have swap := fun {fs : List Frame} => traces (fs := fs) (u := r) remaining (.nil (s := RepeatedTrace.initial))
  constructor <;> intro h <;> obtain ⟨fs,path,rfl⟩ := h.labels
  · exact (swap.mp path).steps
  · exact (swap.mpr path).steps

theorem terminal_read (remaining : Paired) (pre : Steps (RefStep (oracle remaining)) k RepeatedTrace.initial r)
    (stop : Terminal (RefStep (oracle remaining)) r) :
    k = 39 ∧ ∀ v, AmbientCopySpec.reference.denotes r v ↔ source.NormalFormOf v := by
  have halted := (ref_terminal_iff compareRequests r).mpr ((ref_terminal_iff _ r).mp stop)
  obtain ⟨count,reads⟩ := RepeatedCoverageFrontier.terminal_read ((steps remaining).mp pre) halted
  refine ⟨count,fun v => (reads v).trans ⟨fun eq => eq ▸ HistoryOracle.RepeatedFullRuns.source_normal,
    fun nf => HistoryOracle.RepeatedFullRuns.source_normal.unique nf⟩⟩

theorem traces_of_answers (h : Answers (meaning remaining) o) :
    Trace (RefFire o) fs RepeatedTrace.initial r ↔ Trace (RefFire compareRequests) fs RepeatedTrace.initial r :=
  (OracleTransport.AgreeOnRuns.trace_iff (answers_agree h) closed (.nil (s := RepeatedTrace.initial))).trans (traces remaining .nil)

private theorem prefix_bound (h : Answers (meaning remaining) o)
    (pre : Steps (RefStep o) k RepeatedTrace.initial r) : k ≤ 39 := by
  obtain ⟨fs,path,rfl⟩ := pre.labels
  have native := ((traces_of_answers h).mp path).steps
  let sim := FrontCopyFanRefinement.refinement
  obtain ⟨g,physical,_⟩ := sim.replay_length (fun edge => FrontCopyMachine.commit_visible edge)
    (sim.initial _ _ closed) native
  obtain ⟨_,known,halt,_,_,_⟩ := RepeatedCoverageFrontier.all_maximal
  obtain ⟨_,length,_⟩ := Schedule.completePrefix sim.diamond known halt physical
  omega

/-- Every maximal reference schedule of this input halts. The concrete
    history and endpoint may vary. Its length and root meaning are fixed. -/
theorem maximal_read (h : Answers (meaning remaining) o) (run : Schedule.MaximalRun (RefStep o) RepeatedTrace.initial outcome) :
    ∃ r, outcome = some (39,r) ∧ ∀ v, AmbientCopySpec.reference.denotes r v ↔ source.NormalFormOf v := by
  cases run with
  | finite path halt =>
    have stop := (ref_terminal_iff (oracle remaining) _).mpr ((ref_terminal_iff o _).mp halt)
    obtain ⟨rfl,root⟩ := terminal_read remaining ((OracleTransport.AgreeOnRuns.steps_iff (answers_agree h) closed).mp path) stop
    exact ⟨_,rfl,root⟩
  | infinite seq =>
    obtain ⟨_,pre⟩ := seq.prefixOfLength 40
    have := prefix_bound h pre
    omega

theorem exists_maximal (h : Answers (meaning remaining) o) :
    ∃ r, Schedule.MaximalRun (RefStep o) RepeatedTrace.initial (some (39,r)) := by
  have path := (traces_of_answers h).mpr RepeatedAllScheduleContacts.full
  have stop := (ref_terminal_iff o _).mpr ((ref_terminal_iff _ _).mp RepeatedAllScheduleContacts.halted)
  have run := Schedule.MaximalRun.finite path.steps stop
  obtain ⟨_,eq,_⟩ := maximal_read h run
  exact ⟨_,eq ▸ run⟩

end S8S10.PortOrigin.LampingRepeatedReference
