import S8S10.FrozenChurchDynamicBinding

namespace S8S10.PortOrigin.FrozenChurchBindingRuns

open TwoCommReadbackExample (source numeral closed)
open LampingFrozenAdmission (seed)
open Schedule (Trace Terminal Unlabelled MaximalRun)
open SourceAllowedRuns (Allowed)
open GroupedDynamicBinding (Permits)
open LampingBinderCut (admissible)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev permitted := Allowed fun r p n d => admissible closed r p n d ∧ Permits source r p n d

private theorem forget {admits : SourceAllowedRuns.Admission} (path : Trace (Allowed admits) fs r z) :
    Trace LampingReferenceTraces.AnyFire fs r z := by
  induction path with
  | nil => exact .nil
  | cons one _ ih => exact .cons one.1 ih

private theorem rejects_at {c : SourceHistoryJoin.Contact}
    (member : c ∈ TraceSourceJoin.contacts r.past traceFrames) (ann : c.answer = true)
    (history : FiniteSourceHistory.Reach (FiniteSourceHistory.initial source) s)
    (next : FiniteSourceHistory.step s cut = some u)
    (selected : BindingChoice.select (GroupedDynamicBinding.read c.state c.positive c.negative s cut owner) = some false) :
    ¬ Trace permitted traceFrames r z := by
  intro path
  have allowed : Permits source c.state c.positive c.negative c.answer :=
    ((SourceAllowedRuns.trace_iff (forget path)).mp path c member).2
  have fit := allowed cut owner history next
  exact Bool.noConfusion (ann.symm.trans (LampingPrefixMeaning.unique_of_select selected fit))

/-- The actual ANN in the earlier unreadable run violates source binding
    at the ninth contact, independently of its later choices. -/
theorem rejects_old : ¬ Trace permitted LampingFrozenAdmission.frames seed LampingFrozenAdmission.endpoint := by
  have tested : LampingFrozenAdmission.sites[8]?.any (fun c => c.answer &&
      BindingChoice.select (GroupedDynamicBinding.read c.state c.positive c.negative
        FrozenChurchDynamicBinding.middle [.body] [.fn]) == some false) := by decide +kernel
  obtain ⟨c,atIndex,ok⟩ := (Option.any_eq_true ..).mp tested
  obtain ⟨ann,selected⟩ := Bool.and_eq_true_iff.mp ok
  have mid : FiniteSourceHistory.step (FiniteSourceHistory.initial source) [] = some FrozenChurchDynamicBinding.middle :=
    (Option.some_get _).symm
  have next : FiniteSourceHistory.step FrozenChurchDynamicBinding.middle [.body] = some FrozenChurchDynamicBinding.developed :=
    (Option.some_get _).symm
  exact rejects_at (r := seed) (List.mem_of_getElem? atIndex) ann
    (.cons mid (.refl _)) next (beq_iff_eq.mp selected)

/-- This schedule is used to exhibit a good run. Both the original and
    new source constraints are audited independently at all actual sites. -/
private def witness : Oracle := fun r _ _ => ![13,14,36,37,41,42].contains r.past.length
private def lastState := Nat.repeat (ReferenceDriver.tick witness) 89 seed
private abbrev fs := lastState.past.reverse

private theorem trace : Trace (RefFire witness) fs seed lastState := by
  obtain ⟨_,path⟩ := ReferenceDriver.repeat_prefix witness 89 seed
  obtain ⟨_,tr,_⟩ := path.labels
  unfold fs lastState
  rw [FixedReference.past_of_trace tr]
  simpa only [seed,refInit,List.append_nil,List.reverse_reverse] using tr

private theorem all_choices : Trace permitted fs seed lastState := by
  let raw := LampingReferenceTraces.forget trace
  have old := LampingAdmissionAudit.permitted (fuel := 1) closed trace (by decide +kernel)
  have tested : (TraceSourceJoin.contacts [] fs).all (fun c =>
      !c.answer || (ProducerBindingTransport.key c.state c.positive c.negative).all
        (fun pair => (GroupedDynamicBinding.sockets c.state.initialNet pair).isEmpty)) := by decide +kernel
  apply (SourceAllowedRuns.trace_iff raw).mpr
  intro c member
  refine ⟨(SourceAllowedRuns.trace_iff raw).mp old c member,?_⟩
  change Permits source c.state c.positive c.negative c.answer
  have test := List.all_eq_true.mp tested c member
  intro s u cut owner reach fire
  cases bit : c.answer with
  | false => exact GroupedDynamicBinding.permits_comm cut owner reach fire
  | true => exact GroupedDynamicBinding.permits_of_no_sockets (by simpa [bit] using test) cut owner reach fire

/-- Nonvacuity on the same closed input and conservative translation,
    with every structural step counted and an ordinary root result. -/
theorem returns_nine : ∃ z, MaximalRun (Unlabelled permitted) seed (some (89,z)) ∧
    Readback.graphRoot? (graphOf z.net) = some (numeral 9) ∧
    LampingReferenceTraces.CorrectRoot FrontCopyTerminal.fanObservation source z := by
  have count : fs.length = 89 := by decide +kernel
  have clear : NoActivePair nativeSignature lastState.net := by
    apply (ref_terminal_iff witness lastState).mp
    apply ReferenceDriver.next_none.mp
    apply Option.isNone_iff_eq_none.mp
    decide +kernel
  have root : Readback.graphRoot? (graphOf lastState.net) = some (numeral 9) := by decide +kernel
  refine ⟨lastState,.finite (count ▸ all_choices.steps) ?_,root,numeral 9,?_,
    (LampingProjection.lampingResult_iff closed).mpr TwoCommReadbackExample.normalizes⟩
  · rintro s ⟨f,⟨o,fire⟩,_⟩
    exact (ref_terminal_iff o lastState).mpr clear s ⟨f,fire⟩
  · simp [FrontCopyTerminal.fanObservation,RetainedRoot.atRoot,root]

end S8S10.PortOrigin.FrozenChurchBindingRuns
