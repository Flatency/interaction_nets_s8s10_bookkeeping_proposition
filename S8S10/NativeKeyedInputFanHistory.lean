import S8S10.NativeKeyedSyntaxStack

namespace S8S10.PortOrigin.NativeKeyedInputFanHistory
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey fork)

/-- All surviving negative fans still have source-input producer records.
Beta-only histories establish this automatically; no key freshness axiom. -/
def InputFans (r : RefState) : Prop :=
  ∀ n, (n,.dupNeg) ∈ r.net.nodes → ∃ name, record r n .dupNeg = some (.input name)

theorem initial (o : Oracle) (closed : source.Closed) : InputFans (refInit A source) := by
  intro n node
  have pre : Schedule.Steps (RefStep o) 0 (refInit A source) (refInit A source) := .nil
  obtain ⟨tree,hit⟩ := NativeKeyedFanControl.compiled_recorded closed pre node
  simp only [record,RefState.source_of_steps closed pre,Option.bind_some,CompleteMeetingKeys.vertex] at hit
  obtain ⟨name,rfl,_,_⟩ := TotalProducerHistory.base_input hit
  exact ⟨name,by simpa only [record,RefState.source_of_steps closed pre,Option.bind_some,CompleteMeetingKeys.vertex] using hit⟩

theorem beta (before : InputFans r) (step : RefFire o r f s)
    (rule : f.action = ⟨.lam,.app,none⟩) : InputFans s := by
  cases step with
  | @fire p n a b rhs live selected =>
    obtain rfl := congrArg Action.positive rule
    obtain rfl := congrArg Action.negative rule
    have empty : rhs.nodes = [] := by
      cases bit : o r p n <;> simp only [bit] at selected <;> cases selected <;> rfl
    intro v node
    rcases FanExchangeGraph.contract_member.mp node with ⟨old,hp,hn⟩ | ⟨slot,born,eq⟩
    · obtain ⟨name,hit⟩ := before v old
      exact ⟨name,(NativeResidualBetaGarbage.record_survives (.fire live selected) old hp hn).trans hit⟩
    · simp [empty] at born

theorem trace (before : InputFans r) (run : Schedule.Trace (RefFire o) fs r s)
    (onlyBeta : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩) : InputFans s := by
  induction run with
  | nil => exact before
  | cons one tail ih =>
    exact ih (beta before one (onlyBeta _ (.head _))) (fun f h => onlyBeta f (.tail _ h))

theorem compiled (closed : source.Closed)
    (run : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (onlyBeta : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩) : InputFans r :=
  trace (initial o closed) run onlyBeta

private theorem decoded_input {name : CompiledSiteNames.Name}
    (hit : (fork (.input name)).map Prod.fst = some k) : k = .input name := by
  cases name with
  | root => simp [fork] at hit
  | site path role => cases role <;> simp [fork] at hit; exact hit.symm

/-- Source naming and total producer-history uniqueness imply actual
key separation among surviving input fans. Undecoded `none` is excluded
only for the one observed request, not for all fans globally. -/
theorem unique (closed : source.Closed)
    (pre : Schedule.Steps (RefStep o) count (refInit A source) r)
    (inputs : InputFans r) (one : (i,.dupNeg) ∈ r.net.nodes) (two : (j,.dupNeg) ∈ r.net.nodes)
    (left : labelKey r i .dupNeg = some k) (right : labelKey r j .dupNeg = some k) : i = j := by
  obtain ⟨x,hx⟩ := inputs i one
  obtain ⟨y,hy⟩ := inputs j two
  have get (n) (name) (h : record r n .dupNeg = some (.input name))
      (found : labelKey r n .dupNeg = some k) : k = .input name := by
    apply decoded_input
    simpa only [labelKey,NativeRetainedFanNames.key,LampingReadbackConstruction.nativeFan,
      Bool.false_or,beq_self_eq_true,ite_true,h,Option.bind_some] using found
  have same := (get i x hx left).symm.trans (get j y hy right)
  cases ForkKey.input.inj same
  simp only [record,RefState.source_of_steps closed pre,Option.bind_some,CompleteMeetingKeys.vertex] at hx hy
  exact (TotalProducerHistory.unique (fun _ _ a b => CompiledSiteNames.seed_injective a b) hx hy).1

/-- Both copied fronts decode the *old* request key, proved from the
actual producer records of the chosen firing. -/
theorem front_keys (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (records : NativeKeyedFanControl.Recorded r) (b : Bool) :
    labelKey s (f.before.nextId+(2+b.toNat)) (if b then .dupNeg else .dupPos) =
      labelKey r f.negativeId .dupNeg := by
  cases step with
  | @fire p n a tag rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    rw [NativeKeyedCopiedOperand.native_patch] at selected
    cases selected
    obtain ⟨left,hl⟩ := records live.2.1
    obtain ⟨right,hr⟩ := records live.2.2.1
    have out := NativeKeyedFanControl.record_output (o := o)
      (RefFire.fire live (NativeKeyedCopiedOperand.native_patch _)) hl hr
      (net := NativeKeyedCopiedOperand.patch) (slot := 2+b.toNat)
      (tag := if b then .dupNeg else .dupPos) rfl (by cases b <;> rfl)
    cases b <;>
      change ((record _ _ _).bind fork).map Prod.fst = ((record r n .dupNeg).bind fork).map Prod.fst
    all_goals
      rw [out,hr]
      change ((fork right).map (fun v => (v.1,true))).map Prod.fst = (fork right).map Prod.fst
      cases fork right <;> rfl

/-- Only uniqueness of the *selected* request's actual decoded name
is needed by the physical APP-front barrier. -/
theorem app_fronts_of_sole (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (sole : ∀ v, (v,.dupNeg) ∈ r.net.nodes → labelKey r v .dupNeg = some name → v = f.negativeId)
    (app : (a,.app) ∈ r.net.nodes)
    (body : r.net.HasWire (.port f.positiveId 2) (.port a 2)) :
    NativeKeyedSyntaxStack.AppFronts s.net (labelKey s) (some name) := by
  have wf := reference_compiled_wellFormed closed pre.steps
  cases step with
  | @fire p n pos neg rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    rw [NativeKeyedCopiedOperand.native_patch] at selected
    cases selected
    have reg := FanNativeWires.Regular.of_wellFormed wf
    have ap : a ≠ p := by intro eq; subst a; cases reg.tag_eq app live.2.1
    have an : a ≠ n := by intro eq; subst a; cases reg.tag_eq app live.2.2.1
    intro v node same
    rcases FanExchangeGraph.contract_member.mp node with ⟨old,hp,hn⟩ | ⟨slot,born,eq⟩
    · have back := NativeRetainedFanNames.labelKey_survives (o := o)
        (RefFire.fire live (NativeKeyedCopiedOperand.native_patch _)) old hp hn
      have eq := sole v old (back.symm.trans same)
      exact (hn eq).elim
    · have slotEq : slot = 3 := by
        change (slot,Tag.dupNeg) ∈ [(0,Tag.lam),(1,Tag.lam),(2,Tag.dupPos),(3,Tag.dupNeg)] at born
        simpa using born
      subst slot
      subst v
      refine ⟨a,contract_retains_node app ap an,?_⟩
      apply (FanNativeWires.wire_iff reg live (.inr rfl) (NativeKeyedCopiedOperand.native_patch false) _ _).mpr
      exact .inl ⟨.port p 2,.port a 2,body,by simp [FanNativeWires.route],
        by simp [FanNativeWires.route,ap,an]⟩

/-- If surviving negative fans have input producer records, the
actual request's copied negative front is the sole survivor with that
decoded key. Its position on the old APP result is a physical barrier. -/
theorem app_fronts_of_inputs (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (inputs : InputFans r)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : labelKey r f.negativeId .dupNeg = some name)
    (app : (a,.app) ∈ r.net.nodes)
    (body : r.net.HasWire (.port f.positiveId 2) (.port a 2)) :
    NativeKeyedSyntaxStack.AppFronts s.net (labelKey s) (some name) := by
  have participant : (f.negativeId,.dupNeg) ∈ r.net.nodes := by
    cases step with
    | @fire p n pos neg rhs live selected =>
      obtain rfl := rule.2
      exact live.2.2.1
  exact app_fronts_of_sole closed pre step rule
    (fun _ node matched => unique closed pre.steps inputs node participant matched request) app body

/-- A beta-only compiled prefix, then one copy with body attached to an
APP result: the copied request's negative front is the only surviving
negative fan with that decoded key. Hence the APP-front barrier follows
from actual producer history and splice geometry, not a body-path check. -/
theorem compiled_app_fronts (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (onlyBeta : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : labelKey r f.negativeId .dupNeg = some name)
    (app : (a,.app) ∈ r.net.nodes)
    (body : r.net.HasWire (.port f.positiveId 2) (.port a 2)) :
    NativeKeyedSyntaxStack.AppFronts s.net (labelKey s) (some name) :=
  app_fronts_of_inputs closed pre (compiled closed pre onlyBeta) step rule request app body

/-- Compiled-source entry for the one-copy class. A syntax-certified
retained body and a successful actual operand suffice for compatibility
at *every* actual descendant. Producer separation and per-key path edits
are conclusions, not per-use assumptions. -/
theorem compiled_body_compatible (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (onlyBeta : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : labelKey r f.negativeId .dupNeg = some name)
    (app : (a,.app) ∈ r.net.nodes)
    (outerBody : r.net.HasWire (.port f.positiveId 2) (.port a 2))
    (use : r.net.HasWire e (.port f.positiveId 1))
    (away : e.away f.positiveId f.negativeId)
    (tree : Compiler.SyntaxAt s.net syntaxEnv body t)
    (hit : NativeBalancedFanRead.rawRead s.net (labelKey s) fuel argEnv ctx e = some argument)
    (path : NativeKeyedBodyHeads.Descends (NativeBalancedFanRead.rawMove s.net (labelKey s))
      env ctx body finalEnv finalCtx target) :
    NativeKeyedBetaBody.Compatible (NativeBalancedFanRead.rawMove s.net (labelKey s))
      fuel ctx finalCtx e := by
  have wf := reference_compiled_wellFormed closed pre.steps
  have barrier := compiled_app_fronts closed pre onlyBeta step rule request app outerBody
  have front := (front_keys step rule (NativeKeyedFanControl.compiled_recorded closed pre.steps) false).trans request
  cases step with
  | @fire p n pos neg rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    rw [NativeKeyedCopiedOperand.native_patch] at selected
    cases selected
    have entry : FanNativeWires.route .lam p n r.net.nextId e = some e := by
      cases e with
      | pin => rfl
      | port v slot =>
        change v ≠ p ∧ v ≠ n at away
        simp [FanNativeWires.route,away.1,away.2]
    apply NativeKeyedSyntaxStack.copied_body_compatible wf live use entry _ tree hit path
    simpa only [←front] using barrier

end S8S10.PortOrigin.NativeKeyedInputFanHistory
