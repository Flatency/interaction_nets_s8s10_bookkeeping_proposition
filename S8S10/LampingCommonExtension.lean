import S8S10.LampingFamilyCompletion
import S8S10.LampingResidualBinding
import S8S10.LampingBindingCursor

namespace S8S10.PortOrigin.LampingCommonExtension

open Lamping Lambda Lambda.Labelled
open Source (Addr)
open FiniteSourceHistory (initial run)
open LampingProjection (encode address direction)
open LampingResidualBinding (Tracks)
open LampingWirePreimages (Binds)

/-- A single graph reached by complete-family replay, with one labelled
    term to name the occurrences at its endpoint. -/
structure Target (t : S8S10.Term) where
  term : S8S10.Term
  whole : ParallelHistory (encode t) (encode term)
  complete : CompleteDerivation whole
  graph : AG.ActualNet (AG.Boundary (encode t))
  reachable : AG.GraphReachable (AG.ActualNet.initial (encode t)) graph
  matchesTerm : AG.Matches graph.net (.inl ()) (encode term)
  labels : LTerm
  labelHistory : History whole.derivation.paths (initLabels (encode t)) labels
  labelTerm : labels.erase = encode term

/-- The given native-source prefix and its marked endpoint are kept.
    The suffix is an actual source development from that endpoint. -/
structure Extension (target : Target t) (xs : List Addr) (s : Development.Marked) where
  prefixRun : run (initial t) xs = some s
  pre : ParallelHistory (encode t) (encode s.erase)
  chosen : pre.derivation.paths = xs.map (List.map direction)
  tail : ParallelHistory (encode s.erase) (encode target.term)
  perm : Lambda.PermEq (pre.append tail) target.whole
  atCut : LTerm
  prior : History pre.derivation.paths (initLabels (encode t)) atCut
  cutTerm : atCut.erase = encode s.erase
  suffixLabels : History tail.derivation.paths atCut target.labels

theorem Extension.replay (e : Extension target xs s) :
    ∃ z, run s (e.tail.derivation.paths.map address) = some z ∧ z.erase = target.term := by
  obtain ⟨z,replay,term⟩ := LampingProjection.replay_history e.tail.derivation.valid rfl
  exact ⟨z,replay,LampingProjection.encode_injective term⟩

private theorem extension (legal : run (initial t) xs = some s) (pre : ParallelHistory (encode t) (encode s.erase))
    (chosen : pre.derivation.paths = xs.map (List.map direction)) (included : HistoryPrefix pre target.whole) :
    Nonempty (Extension target xs s) := by
  obtain ⟨tail,perm⟩ := included
  obtain ⟨atCut,prior,cutTerm⟩ := lift_history pre.derivation.valid _ (erase_initLabels _)
  obtain ⟨last,suffixLabels,_⟩ := lift_history tail.derivation.valid _ cutTerm
  have combined : History (pre.append tail).derivation.paths (initLabels (encode t)) last := by
    rw [ParallelHistory.derivation_append]
    exact prior.append suffixLabels
  have same := Labelled.PermEq.labelled_unique perm (erase_initLabels _) combined target.labelHistory
  exact ⟨⟨legal,pre,chosen,tail,perm,atCut,prior,cutTerm,same ▸ suffixLabels⟩⟩

/-- The target is chosen once for a finite family support, before any
    contributing source scripts, physical ports or proposed bindings. -/
theorem universal (closed : t.Closed) (families : List (FamilyClass (encode t))) :
    ∃ target : Target t, target.whole.length ≤ families.length ∧
      DevelopsFamilies target.whole (fun a => familyClassOf a ∈ families) ∧
      ∀ {s xs}, run (initial t) xs = some s → ∀ pre : ParallelHistory (encode t) (encode s.erase),
        pre.derivation.paths = xs.map (List.map direction) → familySupport pre ⊆ families →
        Nonempty (Extension target xs s) := by
  obtain ⟨dst,whole,ok,bound,dev,cover⟩ := LampingFamilyCompletion.finite_cover families
  obtain ⟨z,_,eq⟩ := LampingProjection.replay_history (s := initial t) whole.derivation.valid
    (congrArg encode (FiniteSourceHistory.initial_erase t))
  subst dst
  obtain ⟨g,schemas,tr,match_⟩ := LampingProjection.realize_family ((LampingProjection.index_scoped _ _).mpr closed) whole ok
  obtain ⟨lab,labels,labTerm⟩ := lift_history whole.derivation.valid _ (erase_initLabels _)
  let target : Target t := ⟨z.erase,whole,ok,g,⟨schemas,tr⟩,match_,lab,labels,labTerm⟩
  exact ⟨target,bound,dev,fun legal pre steps sub => extension legal pre steps (cover pre sub)⟩

private theorem script (ran : run (initial t) xs = some s) :
    ∃ pre : ParallelHistory (encode t) (encode s.erase), pre.derivation.paths = xs.map (List.map direction) := by
  let P (a : S8S10.Term) := ∃ pre : ParallelHistory (encode a) (encode s.erase),
    pre.derivation.paths = xs.map (List.map direction)
  exact (congrArg P (FiniteSourceHistory.initial_erase t)).mp (LampingProjection.history_of_run ran)

/-- Two arbitrary finite scripts from one closed source, including
    partial copies of families, reach the same graph interpretation after
    their own source suffixes. Neither source endpoint needs to normalize. -/
theorem two_scripts (closed : t.Closed) (left : run (initial t) xs = some s)
    (right : run (initial t) ys = some u) :
    ∃ target : Target t, Nonempty (Extension target xs s) ∧ Nonempty (Extension target ys u) := by
  obtain ⟨p,hp⟩ := script left
  obtain ⟨q,hq⟩ := script right
  obtain ⟨target,_,_,all⟩ := universal closed (familySupport p ++ familySupport q)
  exact ⟨target,all left p hp (fun _ m => List.mem_append_left _ m),all right q hq (fun _ m => List.mem_append_right _ m)⟩

/-- Select the old endpoints in the checkpoint, then carry their lexical
    link through each actual copy and its enclosing lambda. -/
def Selected (e : Extension target xs s) (accept : Addr → Addr → Prop) (v b : Addr) : Prop :=
  (∃ stamp k, target.labels.subterm (v.map direction) = some (.var stamp k)) ∧
  ∃ ov ob, accept (address ov) (address ob) ∧ Binds e.atCut ov ob ∧
    Tracks e.suffixLabels ov ob (v.map direction) (b.map direction)

private theorem binder_origin {h : History ps a z} (paired : Tracks h ov ob v b) :
    BetaNodeHistoryPreimage h b ob := by
  induction paired with
  | nil => exact .nil _ _
  | cons redex _ owner _ _ ih => exact .one (step := by assumption) redex owner ih

/-- Check the binding on the reachable graph. The two ancestors at the
    earlier checkpoint are recovered independently from the labelled suffix.
    The port selector can describe any one of the four native cells. -/
theorem selected_iff (closed : t.Closed) {target : Target t} (e : Extension target xs s)
    (accept : Addr → Addr → Prop) (v b : Addr) :
    Selected e accept v b ↔
      (∃ edges, LampingBindingCursor.LexicalLoop target.graph.net (.inl ()) v b edges) ∧
      ∃ ov ob, accept (address ov) (address ob) ∧
        BetaNodeHistoryPreimage e.suffixLabels (v.map direction) ov ∧
        BetaNodeHistoryPreimage e.suffixLabels (b.map direction) ob := by
  rw [← LampingBindingCursor.binding_iff target.matchesTerm,← LampingWirePreimages.binds_iff target.labelTerm]
  have closedCut := e.prior.closed (by rw [erase_initLabels]; exact (LampingProjection.index_scoped _ _).mpr closed)
  constructor
  · rintro ⟨⟨_,_,leaf⟩,ov,ob,accepts,bound,track⟩
    exact ⟨track.sound closedCut bound leaf,ov,ob,accepts,track.leaf_origin,binder_origin track⟩
  · rintro ⟨bound,ov,ob,accepts,oldV,oldB⟩
    obtain ⟨stamp,_,_,q,leaf,_,_⟩ := (show Binds _ _ _ from bound)
    obtain ⟨a,c,prior,track⟩ := (LampingResidualBinding.tracks_iff e.suffixLabels closedCut leaf).mp bound
    exact ⟨⟨stamp,_,leaf⟩,a,c,by rwa [track.leaf_origin.unique oldV,(binder_origin track).unique oldB],prior,track⟩

/-- A variable has a residual at the graph endpoint. Neither the identity
    of its lambda nor the fan patch participates in this test. -/
def Survives (e : Extension target xs s) (old : Path) : Prop :=
  ∃ v : Addr, ∃ stamp k, target.labels.subterm (v.map direction) = some (.var stamp k) ∧
    BetaNodeHistoryPreimage e.suffixLabels (v.map direction) old

/-- A whole source cell survives exactly when at least one of its bound
    variables survives. Lexical ownership then supplies the correct copy
    of the binder, even if the original lambda acquired several copies. -/
theorem occupied_iff (closed : t.Closed) {target : Target t} (e : Extension target xs s)
    (accept : Addr → Addr → Prop) :
    (∃ v b, Selected e accept v b) ↔
      ∃ ov ob, accept (address ov) (address ob) ∧ Binds e.atCut ov ob ∧ Survives e ov := by
  constructor
  · rintro ⟨v,b,⟨stamp,k,leaf⟩,ov,ob,accepted,bound,track⟩
    exact ⟨ov,ob,accepted,bound,v,stamp,k,leaf,track.leaf_origin⟩
  · rintro ⟨ov,ob,accepted,oldBound,v,stamp,k,leaf,oldV⟩
    have cutClosed := e.prior.closed (by rw [erase_initLabels]; exact (LampingProjection.index_scoped _ _).mpr closed)
    have endClosed := e.suffixLabels.closed cutClosed
    obtain ⟨owner,q,c,body,split,atLam,_,_,depth⟩ := LTerm.closed_variable_binder endClosed leaf
    have finalBound : Binds target.labels (v.map direction) owner :=
      ⟨stamp,c,body,q,depth ▸ leaf,atLam,split⟩
    obtain ⟨a,z,prior,track⟩ := (LampingResidualBinding.tracks_iff e.suffixLabels cutClosed leaf).mp finalBound
    have varEq := track.leaf_origin.unique oldV
    have ownerEq := LampingResidualBinding.unique_owner (varEq ▸ prior : Binds e.atCut ov z) oldBound
    have back (p : Path) : (address p).map direction = p := by
      induction p with
      | nil => rfl
      | cons d ps ih => cases d <;> exact congrArg (_ :: ·) ih
    exact ⟨v,address owner,⟨stamp,k,leaf⟩,a,z,by rwa [varEq,ownerEq],prior,by simpa only [back] using track⟩

/-- All four cells can be tested on the common graph when every occupied
    checkpoint cell retains at least one variable. Empty cells require no
    witnesses. No assumption on the survival of any specified binder. -/
theorem preserves_iff (closed : t.Closed) {target : Target t} (e : Extension target xs s)
    (ports : Bool → Bool → Addr → Addr → Prop)
    (retains : ∀ i j, (∃ v b, ports i j (address v) (address b) ∧ Binds e.atCut v b) →
      ∃ v b, ports i j (address v) (address b) ∧ Binds e.atCut v b ∧ Survives e v) (d : Bool) :
    PreservesBinding (fun i j => ∃ v b, ports i j (address v) (address b) ∧ Binds e.atCut v b) d ↔
    PreservesBinding (fun i j => ∃ v b, (∃ edges, LampingBindingCursor.LexicalLoop target.graph.net (.inl ()) v b edges) ∧
      ∃ ov ob, ports i j (address ov) (address ob) ∧
        BetaNodeHistoryPreimage e.suffixLabels (v.map direction) ov ∧
        BetaNodeHistoryPreimage e.suffixLabels (b.map direction) ob) d := by
  have eq (i j : Bool) : (∃ ov ob, ports i j (address ov) (address ob) ∧ Binds e.atCut ov ob) ↔
      ∃ v b, Selected e (ports i j) v b := by
    rw [occupied_iff closed]
    exact ⟨retains i j,fun ⟨v,b,port,bound,_⟩ => ⟨v,b,port,bound⟩⟩
  have cell (i j : Bool) := (eq i j).trans (exists_congr fun v => exists_congr fun b =>
    selected_iff closed e (ports i j) v b)
  exact ⟨fun h i j => (h i j).trans (cell i j),fun h i j => (h i j).trans (cell i j).symm⟩

end S8S10.PortOrigin.LampingCommonExtension
