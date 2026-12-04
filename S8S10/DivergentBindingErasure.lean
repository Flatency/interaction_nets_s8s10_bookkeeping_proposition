import S8S10.LampingErasedBindingLoss
import S8S10.NonNormalizingSourceExamples

namespace S8S10.PortOrigin.DivergentBindingErasure

open Lamping Lambda.Labelled
open Source (Addr)
open ReferenceExamples (idTerm dupTerm)
open NonNormalizingSourceExamples (program)
open LampingProjection (encode direction)
open LampingBindingLoss (checkpoint tag OnGraph)
open LampingResidualOrigins (atom)

private def discard (a : Term) : Term := .app (.lam idTerm) a

def source : Term := program (discard (.app dupTerm idTerm))
def copied : Term := program (discard (.app idTerm idTerm))
def surviving : Term := program idTerm

def eraseAt : Addr := [.body,.fn,.arg]
def copyAt : Addr := eraseAt ++ [.arg]
def deadLam (i : Bool) : Addr := copyAt ++ [if i then .arg else .fn]
def deadVar (i : Bool) : Addr := deadLam i ++ [.body]
def headVar : Addr := [.body,.fn,.fn]

private theorem closed : source.Closed := by
  simp [source,program,discard,Term.Closed,Term.Scoped,idTerm,dupTerm,ReferenceExamples.omega]
theorem no_nf (v : Term) : ¬ source.NormalFormOf v := NonNormalizingSourceExamples.no_nf _ v

theorem after_no_nf (v : Term) : ¬ surviving.NormalFormOf v := NonNormalizingSourceExamples.no_nf _ v

/-- Both body variables carry the same initial source occurrence and distinct
    copy words after the actual duplication inside the argument. -/
theorem copies : ∃ u, FiniteSourceHistory.step (FiniteSourceHistory.initial source) copyAt = some u ∧
    u.erase = copied ∧ ∃ x y, RepeatedSource.markAt u (deadVar false) = some x ∧
      RepeatedSource.markAt u (deadVar true) = some y ∧ x.origin = y.origin ∧ x.copies ≠ y.copies := by
  refine ⟨_,rfl,rfl,_,_,rfl,rfl,rfl,?_⟩
  decide

private def post : LTerm := ((checkpoint copied).reduceAt (eraseAt.map direction)).get (by decide)
private theorem reduction : StepAt (eraseAt.map direction) (checkpoint copied) post :=
  reduceAt_step (Option.some_get _).symm

private abbrev G := AG.ActualNet (AG.Boundary (encode source))
private abbrev root : AG.Boundary (encode source) := .inl ()

private theorem actual_beta : ∃ (g h : G) (k : Nat) (raw : Lambda.ParallelHistory (checkpoint copied).erase post.erase),
    AG.GraphReachable (AG.ActualNet.initial (encode source)) g ∧
    AG.Matches g.net root (encode copied) ∧
    AG.LabelledGraphEvent (.beta k) g h root (checkpoint copied) post raw ∧ raw.derivation.paths = [eraseAt.map direction] := by
  let first : Lambda.BetaAt (encode source) (copyAt.map direction) (encode copied) := ⟨_,_,rfl,rfl⟩
  let last := Lambda.singleContraction reduction.betaAt
  let pre := (Lambda.ParallelHistory.nil (encode source)).append (.single (Lambda.singleContraction first))
  have ok : Lambda.CompleteDerivation pre := .step (.nil _) (LampingProjection.initial_family first)
  let red : Lambda.RedexOcc (encode copied) := ⟨eraseAt.map direction,reduction.betaAt.redex⟩
  obtain ⟨g,h,stage⟩ := LampingProjection.realize_stage ((LampingProjection.index_scoped _ _).mpr closed)
    pre ok last (LampingProjection.whole_of_familyAt pre red (by rfl) _)
  obtain ⟨entry,r,e,ss,_,rfl,rfl,atSite,arrived,_,m,_⟩ := stage
  let step := last.reindex (e.betaRecipe.site.betaSyntaxFiber root (checkpoint copied).erase) (fun p => (atSite p).symm)
  have labels : History [eraseAt.map direction] (checkpoint copied) post := .cons reduction (.nil _)
  exact ⟨e.target.graph,e.betaRecipe.target.graph,_,.single step,⟨_,arrived⟩,m,
    .beta e.betaRecipe.kept e.betaRecipe.site e.betaRecipe.sourceIso (.refl _) step.complete labels step.target_eq,rfl⟩

private def atoms : LTerm → List (Option Nat)
  | .var l _ => [l.lastAtom]
  | .lam l b => l.lastAtom :: atoms b
  | .app l f a => l.lastAtom :: (atoms f ++ atoms a)

private theorem member {t u : LTerm} (hit : t.subterm p = some u) : u.label.lastAtom ∈ atoms t := by
  induction p generalizing t with
  | nil =>
    cases t <;> simp only [LTerm.subterm,Option.some.injEq] at hit <;> subst u <;> exact .head _
  | cons d p ih =>
    cases t with
    | var => cases d <;> cases hit
    | lam l b => cases d <;> first | cases hit | exact .tail _ (ih hit)
    | app l f a =>
      cases d with
      | body => cases hit
      | fn => exact .tail _ (List.mem_append_left _ (ih hit))
      | arg => exact .tail _ (List.mem_append_right _ (ih hit))

/-- Any node seen later has a concrete ancestor carrying its last atom. -/
private theorem never_again (hist : History ps post z) (i : Bool) (v : Addr) :
    tag z v ≠ some (atom (deadVar i)) := by
  intro seen
  obtain ⟨node,hit,same⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,_,_,old⟩ := hist.node_preimage_from_lookup hit
  obtain ⟨anc,found,labels,_⟩ := old.lastAtom_constructor hit
  have nowhere : some (atom (deadVar i)) ∉ atoms post := by cases i <;> decide
  exact nowhere (by rw [← same,labels]; exact member found)

private def head (a : LTerm) : Prop := ∃ l b c x u v,
  a = .lam l (.app b (.app c (.var x 0) u) v) ∧ l.lastAtom = some (atom []) ∧ x.lastAtom = some (atom headVar)

private theorem keeps_step (turn : StepAt p a z) (holds : head a) : head z := by
  obtain ⟨l,b,c,x,u,v,rfl,lam,var⟩ := holds
  cases turn with
  | body inner =>
    cases inner with
    | arg => exact ⟨_,_,_,_,_,_,rfl,lam,var⟩
    | fn first => cases first with
      | arg => exact ⟨_,_,_,_,_,_,rfl,lam,var⟩
      | fn bad => cases bad

private theorem head_post : head post := ⟨_,_,_,_,_,_,rfl,rfl,rfl⟩

private theorem keeps (hist : History ps a z) (holds : head a) : head z := by
  induction hist with
  | nil => exact holds
  | cons step _ ih => exact ih (keeps_step step holds)

private theorem wire (match_ : AG.Matches g.net root a.erase) (holds : head a) :
    OnGraph g root a [(headVar,[])] := by
  apply (LampingBindingLoss.onGraph_iff match_).mpr
  obtain ⟨l,b,c,x,u,v,rfl,lam,var⟩ := holds
  exact ⟨_,.head _,headVar,[],⟨x,l,_,[.fn,.fn],rfl,rfl,rfl⟩,var,lam⟩

/-- All actual finite continuations admit a projection. Every projection
    from the fixed post-erasure labels has lost both variable origins even
    as single nodes, while the original head variable/binder wire survives. -/
def AfterErase (h : G) (a : LTerm) : Prop :=
  ∀ (j : G) (ss : List AG.Schema), AG.GraphTrace h j ss →
    (∃ z raw, AG.LabelledGraphProjection h j root ss a z raw) ∧
      ∀ {z raw}, AG.LabelledGraphProjection h j root ss a z raw →
        (∀ i v, tag z v ≠ some (atom (deadVar i))) ∧ OnGraph j root z [(headVar,[])]

private theorem post_closed : Lambda.Closed post.erase := by
  change Lambda.Scoped 0 (encode surviving)
  apply (LampingProjection.index_scoped _ _).mpr
  simp [surviving,program,Term.Scoped,idTerm,dupTerm,ReferenceExamples.omega]

private theorem after_erase {h : G} (reach : AG.GraphReachable (AG.ActualNet.initial (encode source)) h)
    (match_ : AG.Matches h.net root post.erase) : AfterErase h post := by
  have dom := LampingBindingLoss.reachable_domain ((LampingProjection.index_scoped _ _).mpr closed) reach match_
  obtain ⟨flow⟩ := dom.flow
  obtain ⟨hs,zero,⟨balance⟩⟩ := dom.balanced
  intro j ss path
  obtain ⟨z,raw,projection,_,_,_⟩ := path.labelled_projection flow dom.positive balance zero dom.inputs
    dom.transparent match_ post_closed
  refine ⟨⟨z,raw,projection⟩,fun {b r} p => ⟨never_again p.label_history,?_⟩⟩
  have atEnd := (p.target_matches flow dom.positive balance zero dom.inputs dom.transparent match_ post_closed).2
  exact wire atEnd (keeps p.label_history head_post)

/-- At the reachable erasing site the two dynamic copies of the same
    variable bind to their respective lambda. The physical beta has the
    single source contraction at `eraseAt`; its target is still divergent. -/
theorem physical_erasure : ∃ (g h : G) (k : Nat) (a : LTerm)
    (raw : Lambda.ParallelHistory (checkpoint copied).erase a.erase),
    AG.GraphReachable (AG.ActualNet.initial (encode source)) g ∧
    AG.Matches g.net root (encode copied) ∧
    (∀ i j, (∃ edges, LampingBindingCursor.LexicalLoop g.net root (deadVar i) (deadLam j) edges) ↔ i = j) ∧
    AG.GraphStep (.beta k) g h ∧ AG.LabelledGraphEvent (.beta k) g h root (checkpoint copied) a raw ∧
    raw.derivation.paths = [eraseAt.map direction] ∧ a.erase = encode surviving ∧
    AG.Matches h.net root (encode surviving) ∧ AfterErase h a := by
  obtain ⟨g,h,k,raw,reach,m,ev,one⟩ := actual_beta
  have match_ : AG.Matches g.net root (checkpoint copied).erase := m
  have ct : Lambda.Closed (checkpoint copied).erase := by
    apply (LampingProjection.index_scoped copied 0).mpr
    simp [copied,program,discard,Term.Scoped,idTerm,dupTerm,ReferenceExamples.omega]
  have dom := LampingBindingLoss.reachable_domain ((LampingProjection.index_scoped _ _).mpr closed) reach match_
  obtain ⟨flow⟩ := dom.flow
  obtain ⟨_,zero,⟨balance⟩⟩ := dom.balanced
  have next := ev.target_matches flow dom.positive balance zero dom.inputs dom.transparent match_ ct
  obtain ⟨ss,arrived⟩ := reach
  have atH := arrived.trans (AG.GraphTrace.single ev.graph_step)
  refine ⟨g,h,k,post,raw,⟨_,arrived⟩,m,fun i j => ?_,ev.graph_step,ev,one,rfl,next,
    after_erase ⟨_,atH⟩ next⟩
  rw [← LampingBindingCursor.binding_iff m]
  cases i <;> cases j <;> decide

end S8S10.PortOrigin.DivergentBindingErasure
