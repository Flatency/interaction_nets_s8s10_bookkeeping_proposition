import S8S10.LampingProjection
import S8S10.Problem
import S8S10.LambdaConfluence
import Lamping.Lamping.NeededGraphExecution

namespace S8S10.PortOrigin.LampingProjection

open Lamping
open Lambda.Labelled (initLabels erase_initLabels)
open FiniteSourceHistory (initial initial_erase)

theorem encode_injective {t v : Term} (eq : encode t = encode v) : t = v := by
  induction t generalizing v with
  | var => cases v <;> simp_all [encode]
  | lam _ ih =>
    cases v <;> simp [encode] at eq ⊢
    exact ih eq
  | app _ _ ihf iha =>
    cases v <;> simp [encode] at eq ⊢
    exact ⟨ihf eq.1,iha eq.2⟩

private theorem encode_beta (step : t.Beta v) : Lambda.Beta (encode t) (encode v) := by
  obtain ⟨p,u,fire,end_⟩ := FiniteSourceHistory.lift_beta (initial t) ((initial_erase t).symm ▸ step)
  simpa only [initial_erase,end_] using (beta_at fire).beta

theorem encode_reduces (steps : t.Reduces v) : Lambda.Betas (encode t) (encode v) := by
  induction steps with
  | refl => exact .refl _
  | step fire _ ih => exact .cons (encode_beta fire) ih

theorem betaNF_encode (v : Term) : Lambda.BetaNF (encode v) ↔ v.normal = true := by
  rw [Term.normal_iff_no_beta]
  constructor
  · intro nf w step
    obtain ⟨p,fire⟩ := Lambda.beta_iff_betaAt.mp (encode_beta step)
    exact nf ⟨p,fire.redex⟩
  · intro nf r
    obtain ⟨w,fire⟩ := r.contract_exists
    have fromStart : Lambda.BetaAt (encode (initial v).erase) r.val w := by
      simpa only [initial_erase] using fire
    obtain ⟨u,step,_⟩ := step_of_beta_at fromStart
    exact nf _ (initial_erase v ▸ FiniteSourceHistory.step_beta step)

/-- The original Lamping graph reaches an executable graph whose root
    reader returns the indicated term and whose readback passes the finite
    redex test. There is no input normalizability or graph halt premise. -/
def LampingResult (t v : Term) : Prop :=
  let original := (initLabels (encode t)).erase
  ∃ (g : AG.Readback.ExecutableNet (AG.Boundary original)) (schemas : List AG.Schema)
    (domain : AG.Readback.ReadbackDomain g.graph.net (.inl ())),
    AG.GraphTrace (AG.ActualNet.initial original) g.graph schemas ∧
    g.readback (.inl ()) domain = encode v ∧
    Lambda.isBetaNormal (g.readback (.inl ()) domain) = true

/-- Every finite trace with a normal root observation gives a source NF.
    Conversely the upstream needed evaluator supplies a graph for every
    closed source NF. Its scheduling policy appears only in this direction. -/
theorem lampingResult_iff (closed : t.Closed) : LampingResult t v ↔ t.NormalFormOf v := by
  constructor
  · rintro ⟨g,schemas,domain,trace,reads,normal⟩
    obtain ⟨_,_,u,_,_,_,_,reduces,matching,_⟩ := project closed g.graph trace
    have same := encode_injective ((g.readback_eq_of_matches _ domain matching).symm.trans reads)
    exact ⟨same ▸ reduces,(betaNF_encode _).mp ((Lambda.isBetaNormal_eq_true_iff _).mp (reads ▸ normal))⟩
  · intro nf
    have sc := (index_scoped t 0).mpr closed
    have has : Lambda.HasNF (encode t) := ⟨_,encode_reduces nf.1,(betaNF_encode _).mpr nf.2⟩
    let state := (AG.Readback.normalizeNeededGraph (encode t) sc has).val
    obtain ⟨normal,_,schemas,_,_,trace,_⟩ := AG.Readback.normalizeNeededGraph_spec (encode t) sc has
    obtain ⟨_,_,u,_,_,_,_,reduces,matching,_⟩ := project closed state.graph.graph trace
    have reads : state.term = encode u.erase :=
      state.graph.readback_eq_of_matches _ state.invariant.readbackDomain matching
    have normal' : Lambda.BetaNF state.term := normal
    have sourceNF : t.NormalFormOf u.erase := ⟨reduces,(betaNF_encode _).mp (reads ▸ normal')⟩
    exact ⟨state.graph,schemas,state.invariant.readbackDomain,trace,
      (sourceNF.unique nf) ▸ reads,(Lambda.isBetaNormal_eq_true_iff _).mpr normal'⟩

/-- Each syntax position of a proposed result has a root path with the
    right constructor. Variable observations carry the de Bruijn index. -/
def RootDescribes {B : Type} [Graph.FiniteNames B] (g : AG.ActualNet B) (root : B)
    (claimed : Lambda.Term) : Prop :=
  ∀ p node, Lambda.subtermAt claimed p = some node → ∃ access : AG.RootAccess g.net root,
    AG.accessWord g.net access.val = p ∧ AG.Observes g.net access.val (AG.syntaxShape node)

theorem rootDescribes_iff {B : Type} [Graph.FiniteNames B] {g : AG.ActualNet B} {root : B}
    (matching : AG.Matches g.net root actual) :
    RootDescribes g root claimed ↔ claimed = actual := by
  constructor
  · intro probes
    apply AG.syntaxShape_ext
    intro p node found
    obtain ⟨access,word,seen⟩ := probes p node found
    obtain ⟨f,corr,_⟩ := matching
    obtain ⟨atPos,other,atNode,shape⟩ := corr access
    exact ⟨other,(atPos.symm.trans word) ▸ atNode,AG.Observes.unique g.net seen shape⟩
  · intro equal
    subst claimed
    intro p node found
    let pos : Lambda.Position actual := ⟨p,Option.isSome_iff_exists.mpr ⟨_,found⟩⟩
    obtain ⟨access,word,other,atNode,seen⟩ := AG.Matches.observation g.net matching pos
    have same : other = node := Option.some.inj (atNode.symm.trans found)
    exact ⟨access,word,same ▸ seen⟩

/-- To certify a native reader's proposed finite output, check its syntax
    and binder at each position against paths on one reachable graph.
    There is no graph-isomorphism or preselected schedule obligation. -/
theorem normalFormOf_iff_root_accesses (closed : t.Closed) : t.NormalFormOf v ↔
    v.normal = true ∧ ∃ g schemas,
      AG.GraphTrace (AG.ActualNet.initial (initLabels (encode t)).erase) g schemas ∧
      RootDescribes g (.inl ()) (encode v) := by
  constructor
  · intro nf
    obtain ⟨g,schemas,domain,trace,read,_⟩ := (lampingResult_iff closed).mpr nf
    obtain ⟨_,_,u,_,_,_,_,_,matching,_⟩ := project closed g.graph trace
    exact ⟨nf.2,g.graph,schemas,trace,(rootDescribes_iff matching).mpr
      (read.symm.trans (g.readback_eq_of_matches _ domain matching))⟩
  · rintro ⟨normal,g,_,trace,probes⟩
    obtain ⟨_,_,u,_,_,_,_,reduces,matching,_⟩ := project closed g trace
    have same := encode_injective ((rootDescribes_iff matching).mp probes)
    exact ⟨same.symm ▸ reduces,normal⟩

/-- An equivalent formulation of the existing public reference contract.
    Both graph obligations quantify exactly the original placements and
    observations. The native fan-answer obligation stays explicit. -/
theorem referenceAdequate_iff_lamping (meaning : Paired) (o : Oracle) (obs : ReferenceObservation) :
    ReferenceAdequate meaning o obs ↔ Answers meaning o ∧
      (∀ {A t k r}, t.Closed → Schedule.Steps (RefStep o) k (refInit A t) r →
        Schedule.Terminal (RefStep o) r → ∃ v, obs.denotes r v ∧ LampingResult t v) ∧
      (∀ {t v}, t.Closed → LampingResult t v → ∃ k r,
        Schedule.Steps (RefStep o) k (refInit allLAPP t) r ∧
        Schedule.Terminal (RefStep o) r ∧ obs.denotes r v) := by
  constructor
  · intro base
    refine ⟨base.answers,?_,?_⟩
    · intro A t k r closed pre halt
      obtain ⟨v,reads,nf⟩ := base.sound closed pre halt
      exact ⟨v,reads,(lampingResult_iff closed).mpr nf⟩
    · intro t v closed result
      exact base.frozenComplete closed ((lampingResult_iff closed).mp result)
  · rintro ⟨answers,sound,complete⟩
    refine { answers := answers, sound := ?_, frozenComplete := ?_ }
    · intro A t k r closed pre halt
      obtain ⟨v,reads,result⟩ := sound closed pre halt
      exact ⟨v,reads,(lampingResult_iff closed).mp result⟩
    · intro t v closed nf
      exact complete closed ((lampingResult_iff closed).mpr nf)

end S8S10.PortOrigin.LampingProjection
