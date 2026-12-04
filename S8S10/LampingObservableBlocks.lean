import S8S10.LampingExactFamilyReplay
import Lamping.Lamping.ReachableJointRepresentation

namespace S8S10.PortOrigin.LampingObservableBlocks

open Lamping
open Lambda (Path Marked ParallelStep ParallelHistory CompleteDerivation CompleteFamilyStep FamilyStepsOrSilent PermEq)
open Lambda.Labelled (LTerm INIT)
open LampingExactFamilyReplay (blocks blocks_flatten)
open LampingPortContinuation (Point)
open LampingProjection (encode)

/-- A complete development of a nonempty valid family contracts at least
    one occurrence. With no contractions its representative still survives. -/
theorem family_paths_nonempty {h : ParallelStep F t u} {prior : ParallelHistory m t}
    (whole : CompleteFamilyStep prior h) : h.paths ≠ [] := by
  obtain ⟨_,r,member,_⟩ := whole
  rcases h with ⟨paths,final,⟨steps,finished⟩,erased⟩
  change paths ≠ []
  rintro rfl
  cases steps
  have live := (Marked.mem_setResidualPositions F _ r.val).mpr
    ⟨r.val,member,(Marked.initial_residual F t r r.val).mpr rfl⟩
  rw [finished] at live
  exact List.not_mem_nil live

private theorem flatten_filter (xs : List (List α)) :
    (xs.filter (fun c => !c.isEmpty)).flatten = xs.flatten := by
  induction xs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [ih]

/-- Every nonempty boundary keeps its very same complete-development
    step. The proof transports family membership through deletion of the
    preceding empty selections. -/
private theorem retain (raw : ParallelHistory t u) (prior other : ParallelHistory m t)
    (perm : PermEq prior other) (certified : FamilyStepsOrSilent prior raw) (complete : CompleteDerivation other) :
    ∃ req : ParallelHistory t u, CompleteDerivation (other.append req) ∧
      blocks req = (blocks raw).filter (fun c => !c.isEmpty) ∧ PermEq raw req ∧ req.Observable := by
  induction raw generalizing m with
  | nil t => exact ⟨.nil _,by simpa using complete,rfl,.refl _,.nil _⟩
  | @cons src mid dst F step tail ih =>
    cases certified with
    | cons first rest =>
      rcases first with empty | whole
      · subst F
        have stop := step.endpoint (ParallelStep.empty src)
        subst mid
        have now_ : PermEq (prior.append (.single step)) other := by
          simpa only [ParallelHistory.append_nil] using (PermEq.comp perm (PermEq.empty step))
        obtain ⟨req,done_,kept,eqv,observable⟩ := ih _ other now_ rest complete
        exact ⟨req,done_,by simpa [blocks,step.empty_paths] using kept,
          (PermEq.comp (.empty step) (.refl tail)).trans eqv,observable⟩
      · have next := CompleteDerivation.step complete (whole.prefix_permutation perm)
        obtain ⟨req,done_,kept,eqv,observable⟩ := ih _ _ (perm.append (.single step)) rest next
        have positive : (!step.paths.isEmpty) = true := by simpa using family_paths_nonempty whole
        refine ⟨.cons step req,?_,?_,PermEq.comp (.refl (.single step)) eqv,.cons whole.nonempty observable⟩
        · simpa only [ParallelHistory.append_assoc,ParallelHistory.single,ParallelHistory.append] using done_
        · simp only [blocks,List.filter_cons,positive,if_true,kept]

theorem normalize (raw : ParallelHistory t u) (prior : ParallelHistory m t)
    (certified : FamilyStepsOrSilent prior raw) (complete : CompleteDerivation prior) :
    ∃ req : ParallelHistory t u, CompleteDerivation (prior.append req) ∧
      blocks req = (blocks raw).filter (fun c => !c.isEmpty) ∧
      req.derivation.paths = raw.derivation.paths ∧ PermEq raw req ∧ req.Observable := by
  obtain ⟨req,done_,kept,perm,seen⟩ := retain raw prior prior (.refl _) certified complete
  exact ⟨req,done_,kept,by rw [← blocks_flatten,kept,flatten_filter,blocks_flatten],perm,seen⟩

/-- For a projection from a closed initial encoding, Flatency supplies the
    representation invariant at its physical sites. Removing exactly the
    empty beta blocks yields a complete source derivation at the same target. -/
theorem of_projection {original target : LTerm} (initial : INIT original) (closed : Lambda.Closed original.erase)
    {g : AG.ActualNet (AG.Boundary original.erase)} {raw : ParallelHistory original.erase target.erase}
    (actual : AG.LabelledGraphProjection (AG.ActualNet.initial original.erase) g (.inl ()) ss original target raw) :
    ∃ req : ParallelHistory original.erase target.erase, CompleteDerivation req ∧
      blocks req = (blocks raw).filter (fun c => !c.isEmpty) ∧
      req.derivation.paths = raw.derivation.paths ∧ PermEq raw req ∧ req.Observable := by
  obtain ⟨flow⟩ := AG.encode_flowBalance original.erase 0
  obtain ⟨balance⟩ := AG.encode_indexed_balance original.erase 0
  have certified := actual.family_steps_of_source_rep (actual.initial_source_chain_rep initial closed)
    initial (.nil original.erase) (.nil original) flow rfl balance rfl
    (AG.encode_closed_independence original.erase closed 0).rootInputs
    (AG.encode_closed_transparency original.erase closed 0) (AG.encode_closed_matches original.erase closed 0) closed
  exact normalize raw (.nil _) certified (.nil _)

private theorem change_source {src dst : Lambda.Term} (eq : src = startTerm) (req : ParallelHistory src dst)
    (whole : CompleteDerivation req) : ∃ r : ParallelHistory startTerm dst, CompleteDerivation r ∧
    blocks r = blocks req ∧ r.derivation.paths = req.derivation.paths := by
  subst startTerm
  exact ⟨req,whole,rfl,rfl⟩

/-- The same source witness on the ordinary encoding of the S8S10 input.
    Its marked replay therefore recovers every recorded prefix ending at
    a retained round boundary. -/
theorem of_point (ct : t.Closed) (p : Point t g ss a raw s) :
    ∃ req : ParallelHistory (encode t) a.erase, CompleteDerivation req ∧
      blocks req = (blocks raw).filter (fun c => !c.isEmpty) ∧
      req.derivation.paths = raw.derivation.paths := by
  have closed : Lambda.Closed (LampingPortContinuation.start t).erase := by
    simpa only [LampingPortContinuation.start,Lambda.Labelled.erase_initLabels] using
      (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨req,whole,kept,paths,_,_⟩ := of_projection (Lambda.Labelled.init_is_INIT _) closed p.projected
  obtain ⟨r,done_,br,pr⟩ := change_source (Lambda.Labelled.erase_initLabels (encode t)) req whole
  exact ⟨r,done_,br.trans kept,pr.trans paths⟩

end S8S10.PortOrigin.LampingObservableBlocks
