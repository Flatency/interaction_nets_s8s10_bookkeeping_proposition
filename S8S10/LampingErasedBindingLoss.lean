import S8S10.LampingContactBindingLoss
import S8S10.LampingErasedReferenceChoices

namespace S8S10.PortOrigin.LampingErasedBindingLoss

open Lamping Lambda.Labelled
open LampingBindingLoss
open LampingProjection (encode)
open LampingErasedReferenceChoices (joinedTerm rows pair source_view)
open LampingReadingObstructions.ErasedArgument (source closed contact reached)
open LampingForkSourceSquare (variableAt binder)
open ReferenceExamples (idTerm omega)
open Development (Mark Marked)
open FiniteSourceHistory (initial step run)
open Source (Addr)

def cell (i j : Bool) : LampingBindingLoss.Cell := [(.arg :: variableAt i j,.arg :: binder i)]

private theorem valid (i j : Bool) : ∀ v b, (v,b) ∈ cell i j → Source.binderAt joinedTerm v = some b := by
  intro v b mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
  cases i <;> cases j <;> decide

private theorem locally_closed : joinedTerm.Closed := by
  simp [joinedTerm,Term.Closed,Term.Scoped,idTerm,omega,ReferenceExamples.dupTerm]

/-- Arbitrarily much work in the discarded argument is allowed. When the
    result is I, its two surviving marks come from the body of the function. -/
private theorem identity_marks (a w l v : Mark) (arg z : Marked) (ps : List Addr)
    (legal : run (.app a (.lam w (.lam l (.var v 0))) arg) ps = some z)
    (endTerm : z.erase = idTerm) : z = .lam l (.var v 0) := by
  induction ps generalizing arg with
  | nil => cases legal; cases endTerm
  | cons p ps ih =>
    obtain ⟨mid,turn,tail⟩ := Option.bind_eq_some_iff.mp legal
    cases p with
    | nil =>
      have hm : mid = .lam l (.var v 0) := (Option.some.inj (turn.symm.trans rfl))
      subst mid
      cases ps with
      | nil => exact (Option.some.inj tail).symm
      | cons q qs =>
        obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp tail
        exact False.elim (((Term.normal_iff_no_beta _).mp rfl) _ (FiniteSourceHistory.step_beta h))
    | cons d p =>
      cases d with
      | body => contradiction
      | fn =>
        rw [FiniteSourceHistory.step_fn,Option.map_eq_some_iff] at turn
        obtain ⟨_,h,_⟩ := turn
        exact False.elim (((Term.normal_iff_no_beta _).mp rfl) _ (FiniteSourceHistory.step_beta h))
      | arg =>
        rw [FiniteSourceHistory.step_arg,Option.map_eq_some_iff] at turn
        obtain ⟨arg',_,rfl⟩ := turn
        exact ih arg' tail

private theorem argument_gone (hist : History ps (checkpoint joinedTerm) z)
    (matchI : z.erase = encode idTerm) (i j : Bool) : ¬ Tagged z (cell i j) := by
  obtain ⟨image,ran,endTerm⟩ := LampingProjection.replay_history (s := initial joinedTerm) hist.betaHistory
    ((congrArg encode (FiniteSourceHistory.initial_erase joinedTerm)).trans (checkpoint_erase joinedTerm).symm)
  have erased := LampingProjection.encode_injective (endTerm.trans matchI)
  have eq := identity_marks _ _ _ _ _ _ _ ran erased
  rintro ⟨w,mem,v,b,_,varTag,_⟩
  obtain rfl := List.mem_singleton.mp mem
  have stamps := LampingResidualOrigins.history_atoms hist ran v
  obtain ⟨old,found,same⟩ := Option.map_eq_some_iff.mp (stamps.symm.trans varTag)
  have origin := LampingResidualOrigins.atom_inj same
  rw [eq,origin] at found
  cases v with
  | nil => simp [LampingResidualOrigins.originAt,RepeatedSource.markAt] at found
  | cons d p =>
    cases d <;> cases p <;> simp [LampingResidualOrigins.originAt,RepeatedSource.markAt] at found

private abbrev G := AG.ActualNet (AG.Boundary (encode source))
private abbrev root : AG.Boundary (encode source) := .inl ()

/-- At every matching graph and for every aligned finite continuation that
    reads I, the four distinct source wires have all disappeared. Each cell
    retains its first-loss witness on that very run. -/
theorem all_four_losses {g : G} (reach : AG.GraphReachable (AG.ActualNet.initial (encode source)) g)
    (matched : AG.Matches g.net root (encode joinedTerm)) {frames}
    (aligned : Aligned g root (checkpoint joinedTerm) frames)
    (result : AG.Matches (endAt g (checkpoint joinedTerm) frames).1.net root (encode idTerm)) :
    (∀ i j, FirstLoss root (cell i j) g (checkpoint joinedTerm) frames ∧
      ¬ OnGraph (endAt g (checkpoint joinedTerm) frames).1 root (endAt g (checkpoint joinedTerm) frames).2 (cell i j)) ∧
    (∀ d, PreservesBinding (fun i j => Recorded root (cell i j) g (checkpoint joinedTerm) frames) d ↔ d = false) := by
  have dom := reachable_domain ((LampingProjection.index_scoped _ _).mpr closed) reach
    (show AG.Matches g.net root (checkpoint joinedTerm).erase by rwa [checkpoint_erase])
  have ct : Lambda.Closed (checkpoint joinedTerm).erase :=
    checkpoint_erase _ ▸ (LampingProjection.index_scoped _ _).mpr locally_closed
  obtain ⟨⟨_,hist⟩,matchEnd⟩ := endpoint_history aligned dom ct
  constructor
  · intro i j
    have gone := argument_gone hist (matchEnd.unique result) i j
    have empty := fun loop => gone ((onGraph_iff matchEnd).mp loop)
    exact ⟨(loss_iff aligned dom ct).mpr ⟨(tagged_checkpoint (valid i j)).mpr (by simp [cell]),empty⟩,empty⟩
  · intro d
    rw [← preserves_iff aligned dom locally_closed cell valid]
    cases d <;> unfold PreservesBinding <;> decide

/-- Realize the two inner source contractions, then expose the root family.
    This produces one reachable, physical erasing beta with both matches. -/
theorem erasing_step : ∃ (g h : G) (k : Nat), AG.GraphReachable (AG.ActualNet.initial (encode source)) g ∧
    AG.Matches g.net root (encode joinedTerm) ∧ AG.GraphStep (.beta k) g h ∧
    AG.Matches h.net root (encode idTerm) := by
  let first : Lambda.BetaAt (encode source) [.arg,.arg,.body] (encode joinedTerm) := ⟨_,_,rfl,rfl⟩
  let second : Lambda.BetaAt (encode joinedTerm) [.arg] (encode joinedTerm) := ⟨_,_,rfl,rfl⟩
  let last : Lambda.BetaAt (encode joinedTerm) [] (encode idTerm) := ⟨_,_,rfl,rfl⟩
  let p := (Lambda.ParallelHistory.nil (encode source)).append (.single (Lambda.singleContraction first))
  have ok : Lambda.CompleteDerivation p := .step (.nil _) (LampingProjection.initial_family first)
  let r : Lambda.RedexOcc (encode joinedTerm) := ⟨[.arg],second.redex⟩
  let q := p.append (.single (Lambda.singleContraction second))
  have ok' : Lambda.CompleteDerivation q := .step ok
    (LampingProjection.whole_of_familyAt p r (by rfl) (Lambda.singleContraction second))
  let rootRedex : Lambda.RedexOcc (encode joinedTerm) := ⟨[],last.redex⟩
  obtain ⟨g,h,stage⟩ := LampingProjection.realize_stage ((LampingProjection.index_scoped _ _).mpr closed)
    q ok' (Lambda.singleContraction last)
    (LampingProjection.whole_of_familyAt q rootRedex (by rfl) _)
  obtain ⟨_,_,_,_,_,_,_,_,arrived,beta,old,next⟩ := stage
  exact ⟨g,h,_,⟨_,arrived⟩,old,beta,next⟩

/-- Identify the native encounter by its two producers, and use a single real
    erasing beta to test the four cells together. Neither the label history
    nor an oracle answer is an input. -/
theorem native_erasure (prefixRun : Schedule.Steps (RefStep o) k (refInit (fun _ => true) source) r)
    (named : ProducerBindingTransport.key r p n = some pair) :
    LampingReferencePaths.SourceView source r p n rows joinedTerm ∧
    ∃ (g h : G) (idx : Nat) (frames : List (LampingBindingLoss.Frame (AG.Boundary (encode source)))),
      AG.GraphReachable (AG.ActualNet.initial (encode source)) g ∧
      moves frames = [(.beta idx,h)] ∧ Aligned g root (checkpoint joinedTerm) frames ∧
      AG.Matches g.net root (encode joinedTerm) ∧ AG.Matches h.net root (encode idTerm) ∧
      (∀ i j, FirstLoss root (cell i j) g (checkpoint joinedTerm) frames ∧
        ¬ OnGraph h root (endAt g (checkpoint joinedTerm) frames).2 (cell i j)) ∧
      ∀ d, LampingContactBindingLoss.Selects g root joinedTerm frames rows d ↔ d = false := by
  obtain ⟨st,seen⟩ := LampingErasedReferenceChoices.exposed
  have initialNet : r.initialNet = contact.initialNet := (RefState.initialNet_of_steps prefixRun).trans
    (RefState.initialNet_of_steps (reached o)).symm
  have view : LampingReferencePaths.SourceView source r p n rows joinedTerm := by
    refine .inr ⟨pair,[],[],st,named,⟨_,.nil _,.nil _,rfl⟩,initialNet ▸ seen,?_,(LampingErasedReferenceChoices.bindings seen).1⟩
    rw [initialNet]; exact (LampingErasedReferenceChoices.bindings seen).2
  refine ⟨view,?_⟩
  obtain ⟨g,h,idx,reach,old,beta,term⟩ := erasing_step
  have dom := reachable_domain ((LampingProjection.index_scoped _ _).mpr closed) reach
    (show AG.Matches g.net root (checkpoint joinedTerm).erase by rwa [checkpoint_erase])
  have ct : Lambda.Closed (checkpoint joinedTerm).erase :=
    checkpoint_erase _ ▸ (LampingProjection.index_scoped _ _).mpr locally_closed
  obtain ⟨frames,same,aligned⟩ := annotate (path := [(.beta idx,h)]) (g := g) ⟨beta,trivial⟩ dom ct
  have endGraph : (endAt g (checkpoint joinedTerm) frames).1 = h := by
    cases frames with
    | nil => cases same
    | cons frame rest =>
      obtain ⟨s,x,b⟩ := frame
      cases rest <;> simp_all [moves,endAt]
  refine ⟨g,h,idx,frames,reach,same,aligned,old,term,?_,?_⟩
  · simpa only [endGraph] using (all_four_losses reach old aligned (endGraph ▸ term)).1
  · intro d
    rw [LampingContactBindingLoss.selects_iff closed view reach old aligned]
    cases d <;> decide +kernel

end S8S10.PortOrigin.LampingErasedBindingLoss
