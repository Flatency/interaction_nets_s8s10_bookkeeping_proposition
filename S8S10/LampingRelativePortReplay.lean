import S8S10.LampingObservableBlocks
import S8S10.FamilyWindowCuts
import S8S10.LampingFamilyCompletion

namespace S8S10.PortOrigin.LampingRelativePortReplay

open Lamping
open Lambda (ParallelHistory PermEq CompleteDerivation FamilyClass HistoryPrefix familySupport roundFamilySupport)
open Lambda.Labelled (LTerm INIT)
open AG (ActualNet Boundary LabelledGraphProjection)
open AG.ExposureScheduling (AuxExposureDomain computeGivenFamilyExposure labelledExposureOccurrence_of_redex)
open AG.Readback (ExecutableNet)
open LampingExactFamilyReplay (blocks)
open LampingPortContinuation (Point start script)
open LampingProjection (encode address)
open LampingFamilyCompletion (RoundsFrom)

/-- Resume a particular projection at its actual graph, including when an
    earlier graph beta represented an empty source step. Only the new rounds
    are prescribed, in their given chronological order. -/
theorem resume {original cur : LTerm} {g : ExecutableNet (Boundary original.erase)}
    {dirs : Boundary original.erase → Bool} (init : INIT original) (ct : Lambda.Closed original.erase)
    {raw pre : ParallelHistory original.erase cur.erase}
    (past : LabelledGraphProjection (ActualNet.initial original.erase) g.graph (.inl ()) ss original cur raw)
    (domain : AuxExposureDomain g.graph (.inl ()) cur.erase dirs)
    (perm : PermEq raw pre) (same : raw.derivation.paths = pre.derivation.paths)
    {tail : ParallelHistory cur.erase dst} (rounds : RoundsFrom pre tail) :
    ∃ (h : ExecutableNet (Boundary original.erase)) (ds : List AG.Schema) (a : LTerm)
      (more : ParallelHistory cur.erase a.erase) (e : a.erase = dst),
      LabelledGraphProjection g.graph h.graph (.inl ()) ds cur a more ∧
      PermEq (e ▸ raw.append more) (pre.append tail) ∧
      blocks more = blocks tail ∧
      AuxExposureDomain h.graph (.inl ()) a.erase dirs := by
  classical
  induction rounds with
  | nil => exact ⟨g,[],cur,.nil _,rfl,.iso (.refl _),by simpa using perm,rfl,domain⟩
  | @step t f u tail fire rounds family ih =>
    obtain ⟨h,ds,a,y,e,proj,eq,br,hDom⟩ := ih
    cases e
    have trace := LampingPortContinuation.append past proj
    have paths : (raw.append y).derivation.paths = (pre.append tail).derivation.paths := by
      have extra := congrArg List.flatten br
      simp only [LampingExactFamilyReplay.blocks_flatten] at extra
      simp only [ParallelHistory.derivation_append,Lambda.Derivation.append,same,extra]
    let exposed := computeGivenFamilyExposure h hDom family
      (fun r => labelledExposureOccurrence_of_redex a (trace.label_history.closed ct) r)
    obtain ⟨b,chosen,ep,ev,order,_,co,newDom⟩ :=
      LampingExactFamilyReplay.stage h init ct trace hDom eq paths fire family
    cases ep
    let aux := exposed.trace.labelled_auxiliary_projection exposed.auxOnly (.inl ()) a
    refine ⟨exposed.betaRecipe.target,_,b,_,rfl,
      (LampingPortContinuation.append proj aux).snoc_event ev,?_,?_,newDom⟩
    · simpa only [ParallelHistory.append_assoc,ParallelHistory.append_nil] using co
    · simp only [LampingExactFamilyReplay.blocks_append,Lambda.ParallelHistory.single,blocks,
        br,order,List.append_nil]

/-- Flow, balance, readback and transparency at the supplied checkpoint
    follow from its actual graph prefix. They are not new hypotheses. -/
theorem domain {o a : LTerm} {g : ActualNet (Boundary o.erase)} {x : ParallelHistory o.erase a.erase} (ct : Lambda.Closed o.erase)
    (p : LabelledGraphProjection (ActualNet.initial o.erase) g (.inl ()) ss o a x) :
    AuxExposureDomain g (.inl ()) a.erase AG.initialBoundaryPolarity := by
  have d := LampingProjection.initial_domain ct
  obtain ⟨f⟩ := d.flow
  obtain ⟨levels,zero,⟨balance⟩⟩ := d.balanced
  obtain ⟨ri,matching⟩ := p.target_matches f d.positive balance zero d.inputs d.transparent d.matching ct
  exact ⟨ri,matching,AG.initial_trace_transparency _ ct _ _ p.graph_trace,p.graph_trace.flowBalance f,
    d.positive,levels,zero,p.graph_trace.indexed_balance balance⟩

/-- Count only graph beta events, including empty selections if present. -/
def betaEvent : AG.Schema → Bool
  | .beta _ => true
  | _ => false

theorem event_count {B : Type} [Graph.FiniteNames B] {g h : ActualNet B} {a b : LTerm} {root : B}
    {y : ParallelHistory a.erase b.erase} (p : LabelledGraphProjection g h root ss a b y) :
    ss.countP betaEvent = (blocks y).length := by
  induction p with
  | iso => rfl
  | @cons _ _ _ _ tag _ _ _ _ _ _ event _ ih =>
    cases event with
    | auxiliary _ aux =>
      have skip : betaEvent tag = false := by cases tag <;> first | rfl | exact False.elim (aux _ rfl)
      simpa only [List.countP_cons,skip,ite_false,Bool.false_eq_true,decide_false,Nat.add_zero] using ih
    | beta => simp [betaEvent,LampingExactFamilyReplay.blocks_append,blocks,ih,Lambda.ParallelHistory.single,Nat.add_comm]

private theorem size {t u : Lambda.Term} (x : ParallelHistory t u) : (blocks x).length = x.length := by
  induction x with
  | nil => rfl
  | cons _ _ ih => simp [blocks,ParallelHistory.length,ih,Nat.add_comm]

/-- Keep the given graph prefix and add a suffix after it. The same suffix
    covers every ordinary source request using the listed families. Each
    request has a possibly different source continuation modulo permutation.
    There is no normal-form hypothesis or requirement that an erased port live. -/
theorem cofinal {o a : LTerm} (init : INIT o) (ct : Lambda.Closed o.erase)
    {g : ActualNet (Boundary o.erase)} {raw : ParallelHistory o.erase a.erase}
    (past : LabelledGraphProjection (ActualNet.initial o.erase) g (.inl ()) ss o a raw)
    (wanted : List (FamilyClass o.erase)) :
    ∃ (h : ActualNet (Boundary o.erase)) (ds : List AG.Schema) (b : LTerm) (y : ParallelHistory a.erase b.erase),
      LabelledGraphProjection g h (.inl ()) ds a b y ∧ ds.countP betaEvent ≤ wanted.length ∧
      ∀ {z} (req : ParallelHistory o.erase z), familySupport req ⊆ wanted → HistoryPrefix req (raw.append y) := by
  classical
  obtain ⟨pre,full,_,paths,perm,_⟩ := LampingObservableBlocks.of_projection init ct past
  obtain ⟨dst,tail,rounds,small,_,cover⟩ := LampingFamilyCompletion.extend_cover pre full wanted
  let exe : ExecutableNet (Boundary o.erase) := ⟨g,inferInstance,inferInstance⟩
  obtain ⟨h,ds,b,y,e,proj,co,br,_⟩ := resume (g := exe) init ct past (domain ct past) perm paths.symm rounds
  cases e
  refine ⟨h.graph,ds,b,y,proj,?_,?_⟩
  · rwa [event_count proj,br,size]
  · intro z req selected
    obtain ⟨suffix,eq⟩ := cover req (fun _ x => List.mem_append_right _ (selected x))
    exact ⟨suffix,eq.trans co.symm⟩

end S8S10.PortOrigin.LampingRelativePortReplay
