import S8S10.CompleteKeyDecisionsCore
import S8S10.SourceAllowedRunsCore
import S8S10.TotalProducerPolicy
import S8S10.FiniteNativeReplayCore

namespace S8S10.PortOrigin.CompleteKeyTerminalSchedules
open Schedule (Trace Steps Unlabelled Terminal MaximalRun)
open CompleteKeyReference (Reports reader)
open CompleteKeyDecisions (Selects choose fixed at_key)
open SourceTableSemantics (Fires Justifies)

/-- Uniqueness only: no existence assertion at unvisited keys. -/
def Coherent (D : Reports) (t : Term) : Prop :=
  ∀ {g key a b}, Selects D t g key a → Selects D t g key b → a = b

private theorem chosen (coh : Coherent D t) (hit : Selects D t g key d) :
    choose D t g (some key.1) (some key.2) = d := by
  classical
  cases d with
  | true => simp [choose,hit]
  | false =>
    have no : ¬ Selects D t g key true := fun h => Bool.noConfusion (coh h hit)
    simp [choose,no]

/-- Existing permission fixes the policy bit; no coverage is assumed. -/
theorem answer (coh : Coherent D t) (initial : r.initialNet = compileRoot A t)
    (hit : Justifies (reader D) t r p n d) : fixed D A t r p n = d := by
  obtain ⟨xs,w,⟨key,named,report⟩,selected⟩ := hit
  have pick : Selects D t r.initialNet key d := ⟨xs,w,report,selected⟩
  unfold fixed
  rw [← initial]
  change choose D t r.initialNet (CompleteMeetingKeys.vertex t r p .dupPos)
    (CompleteMeetingKeys.vertex t r n .dupNeg) = d
  obtain ⟨pos,neg⟩ := CompleteMeetingKeys.key_iff.mp named
  rw [pos,neg]
  exact chosen coh pick

/-- Reproduce all literal public frames with this fixed producer policy. -/
theorem replay (coh : Coherent D t) (path : Trace (Fires (reader D) t) fs (refInit A t) z) :
    Trace (RefFire (fixed D A t)) fs (refInit A t) z := by
  suffices go : ∀ {r z fs k}, Steps (RefStep (fixed D A t)) k (refInit A t) r →
      Trace (Fires (reader D) t) fs r z → Trace (RefFire (fixed D A t)) fs r z from go .nil path
  intro r z fs k pre path
  induction path generalizing k with
  | nil => exact .nil
  | cons edge tail ih =>
    obtain ⟨b,native⟩ := edge.1
    have fixedEdge := LampingReadingSpec.switch_at (other := fixed D A t) native
      (fun d bit => answer coh (RefState.initialNet_of_steps pre) (edge.2 d bit))
    exact .cons fixedEdge (ih (pre.snoc ⟨_,fixedEdge⟩))

abbrev seed (A : Placement) (t : Term) :=
  CompiledSiteNames.seed (SourcePlacementRecovery.fromGraph (compileRoot A t)) t

private theorem event_permission (path : Trace (Fires (reader D) t) fs r z)
    (initial : r.initialNet = g) (mem : e ∈ TotalProducerPolicy.events g base r.past fs)
    (fan : e.charge.commit = some (actionOf .dupPos .dupNeg d)) :
    ∃ v f, v.initialNet = g ∧ Justifies (reader D) t v f.positiveId f.negativeId d ∧
      TotalProducerPolicy.event g base v.past f = e := by
  induction path with
  | nil => cases mem
  | @cons r f u fs z edge tail ih =>
    obtain ⟨b,native⟩ := edge.1
    have past : u.past = f :: r.past := by cases native; rfl
    rcases List.mem_cons.mp mem with eq | later
    · have act : f.action = actionOf .dupPos .dupNeg d :=
        Option.some.inj ((congrArg (fun x => x.charge.commit) eq.symm).trans fan)
      exact ⟨r,f,initial,edge.2 d (by rw [act]; rfl),eq.symm⟩
    · exact ih (native.initialNet_eq.trans initial) (past.symm ▸ later)

/-- A terminal witness supplies permission at every waiting fan on every
alternative fixed-policy prefix, including fans not yet fired there. -/
theorem covered (wf : (refInit A t).net.WellFormed nativeSignature bd)
    (cert : Trace (Fires (reader D) t) fs (refInit A t) z)
    (full : Trace (RefFire (fixed D A t)) fs (refInit A t) z)
    (halt : Terminal (RefStep (fixed D A t)) z)
    (pre : Steps (RefStep (fixed D A t)) k (refInit A t) r)
    (live : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) :
    Justifies (reader D) t r p n (fixed D A t r p n) := by
  let g := compileRoot A t
  let base := seed A t
  let policy := choose D t g
  have member := TotalProducerPolicy.active_mem (g := g) (base := base) (choose := policy) wf full halt pre live
  obtain ⟨v,f,iv,paid,eq⟩ := event_permission (g := g) cert rfl member (by rfl)
  have ir : r.initialNet = g := RefState.initialNet_of_steps pre
  obtain ⟨xs,w,⟨key,named,report⟩,selected⟩ := paid
  have old := CompleteMeetingKeys.key_iff.mp named
  have pos := congrArg ProducerEventDiamond.Event.pos eq
  have neg := congrArg ProducerEventDiamond.Event.neg eq
  simp only [TotalProducerPolicy.event,frameOf,actionOf,Cell.core.injEq] at pos neg
  have peq := pos.2
  have neq := neg.2
  rw [pos.1] at peq
  rw [neg.1] at neq
  have vp : CompleteMeetingKeys.vertex t v f.positiveId .dupPos = some key.1 := old.1
  have vn : CompleteMeetingKeys.vertex t v f.negativeId .dupNeg = some key.2 := old.2
  unfold CompleteMeetingKeys.vertex SourcePlacementRecovery.placement at vp vn
  rw [iv] at vp vn
  have here : CompleteMeetingKeys.key t r p n = some key := by
    apply CompleteMeetingKeys.key_iff.mpr
    unfold CompleteMeetingKeys.vertex SourcePlacementRecovery.placement
    rw [ir]
    exact ⟨peq.symm.trans vp,neq.symm.trans vn⟩
  apply (at_key here).mpr
  rw [ir,← iv]
  exact ⟨xs,w,report,selected⟩

private theorem live_of_pair (fire : RefFire o r f u) (bit : f.action.pairing = some d) :
    ActiveAt nativeSignature r.net f.positiveId f.negativeId .dupPos .dupNeg := by
  cases fire with
  | @fire i j a b rhs active patch =>
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fan; exact active
    · simp [frameOf,actionOf,fan] at bit

private theorem recorded (fire : RefFire o r f u) (bit : f.action.pairing = some d) :
    o r f.positiveId f.negativeId = d := by
  cases fire with
  | fire active patch =>
    simp only [frameOf,actionOf] at bit ⊢
    split at bit <;> cases bit <;> rfl

/-- Local equality on already public prefixes, derived from one terminating
witness and coherence, rather than assumed global report determinacy. -/
theorem agrees (coh : Coherent D t) (wf : (refInit A t).net.WellFormed nativeSignature bd)
    (cert : Trace (Fires (reader D) t) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (RefFire (fixed D A t)) (Fires (reader D) t) := by
  have full := replay coh cert
  have stop : Terminal (RefStep (fixed D A t)) z := (ref_terminal_iff _ _).mpr halt
  intro k r pre f u
  obtain ⟨hs,path,_⟩ := pre.labels
  have nativePre := (replay coh path).steps
  constructor
  · intro edge
    apply SourceTableSemantics.of_justified edge
    intro d bit
    have paid := covered wf cert full stop nativePre (live_of_pair edge bit)
    rwa [recorded edge bit] at paid
  · intro edge
    obtain ⟨b,native⟩ := edge.1
    apply LampingReadingSpec.switch_at native
    intro d bit
    exact answer coh (RefState.initialNet_of_steps nativePre) (edge.2 d bit)

/-- All maximal public schedules terminate with the same exact step count
and the same whole graph modulo the repository's graph equivalence. -/
theorem all_schedules (coh : Coherent D t) (wf : (refInit A t).net.WellFormed nativeSignature bd)
    (cert : Trace (Fires (reader D) t) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net)
    (run : MaximalRun (Unlabelled (Fires (reader D) t)) (refInit A t) out) :
    ∃ u, out = some (fs.length,u) ∧ graphOf u.net = graphOf z.net := by
  have nativeRun := (SourceAllowedRuns.AgreesFrom.maximal (agrees coh wf cert halt)).mpr run
  have nativePath := (replay coh cert).steps
  have stop : Terminal (RefStep (fixed D A t)) z := (ref_terminal_iff _ _).mpr halt
  obtain ⟨u,end_,_,same⟩ := TotalProducerPolicy.all_schedules
    (g := compileRoot A t) (base := seed A t) (choose := choose D t (compileRoot A t)) wf nativePath stop nativeRun
  exact ⟨u,end_,same⟩
end S8S10.PortOrigin.CompleteKeyTerminalSchedules
