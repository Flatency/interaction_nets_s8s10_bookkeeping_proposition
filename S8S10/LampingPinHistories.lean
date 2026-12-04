import S8S10.LampingNamedWindow
import S8S10.LampingCurrentSquare

namespace S8S10.PortOrigin.LampingPinHistories

open Lamping
open Source (Addr)
open FiniteSourceHistory (step initial)
open LampingProjection (encode address)
open LampingNamedWindow (socket)
open LampingResidualOrigins (wire)

/-- Recover the source beta that supplied one front's compiler fork.
    The opposite fan and the candidate patch are absent. -/
def cut (A : Placement) (t : Term) (tree : SocketCausality.Tree) (tag : Tag) : Option Addr := do
  let record ← LampingContactTransport.origin A t tree tag
  let fork ← Compiler.CompiledForks.rootLookup A t (← record.request)
  let p := fork.owner.dropLast
  guard (fork.owner == p ++ [.fn])
  return p

def snapshot (A : Placement) (t : Term) (tree : SocketCausality.Tree) (tag : Tag) :=
  (cut A t tree tag).bind (step (initial t))

/-- Read the variable or binder endpoint selected by this port. Its source
    parents are the actual substituted use and the focused occurrence. -/
def read (t : Term) (pin : LampingForkIncidence.Pin) (u : Development.Marked)
    (xs : List Addr) (v b : Addr) : Option (Addr × Addr) := do
  let (var,lam) ← wire u xs v b
  let (target,mark) ← match pin.focus with
    | .binder p => some (p,lam.2)
    | .variable p => some (p,var.2)
    | .any => none
  let [use,leaf] ← SourceMarkWords.origins (initial t) (SourceMarkWords.code mark) | none
  guard (use ∈ pin.group ∧ leaf = target)
  return (use,leaf)

def probe (A : Placement) (t : Term) (name : ProducerBindingTransport.Key) (xs ys : List Addr)
    (i j : Bool) (v b : Addr) : Option ((Addr × Addr) × (Addr × Addr)) := do
  let left ← snapshot A t name.1 .dupPos
  let right ← snapshot A t name.2 .dupNeg
  let p ← socket A t name.1 .dupPos i
  let n ← socket A t name.2 .dupNeg j
  return (← read t p left xs v b, ← read t n right ys v b)

theorem read_positions (ran : FiniteSourceHistory.run (initial u.erase) xs = some result)
    (hit : read t pin u xs v b = some pair) :
    v ∈ FiniteSourceHistory.addresses result ∧ b ∈ FiniteSourceHistory.addresses result := by
  obtain ⟨_,found,_⟩ := Option.bind_eq_some_iff.mp hit
  exact LampingResidualOrigins.wire_positions ran found

/-- Every successful half-port witness uses a genuine lexical wire of a
    matching graph, including when the proposed binder is outside the cut. -/
theorem read_bound {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    (g : Graph.Net AG.signature N B W) (root : B)
    (ran : FiniteSourceHistory.run (initial u.erase) xs = some result)
    (matching : AG.Matches g root (encode result.erase)) (hit : read t pin u xs v b = some pair) :
    LampingProjection.AccessBinds g root v b := by
  obtain ⟨_,found,_⟩ := Option.bind_eq_some_iff.mp hit
  exact (LampingResidualOrigins.wire_domain g root ran matching).mp (Option.isSome_iff_exists.mpr ⟨_,found⟩)

theorem probe_positions (snap : snapshot A t name.1 .dupPos = some u)
    (ran : FiniteSourceHistory.run (initial u.erase) xs = some result)
    (hit : probe A t name xs ys i j v b = some ends) :
    v ∈ FiniteSourceHistory.addresses result ∧ b ∈ FiniteSourceHistory.addresses result := by
  simp only [probe,snap,Option.bind_eq_bind,Option.bind_some] at hit
  obtain ⟨_,_,rem⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨_,_,rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨_,positive,_⟩ := Option.bind_eq_some_iff.mp rem
  exact read_positions ran positive

/-- Independent permutations of the histories used by each port preserve
    even the two pairs of parent addresses. The cuts can be different. -/
theorem permutation (left : snapshot A t name.1 .dupPos = some u)
    (right : snapshot A t name.2 .dupNeg = some z)
    {l l' : Lambda.ParallelHistory (encode u.erase) dst} {h h' : Lambda.ParallelHistory (encode z.erase) dst}
    (lp : Lambda.PermEq l l') (hp : Lambda.PermEq h h') :
    probe A t name (l.derivation.paths.map address) (h.derivation.paths.map address) =
    probe A t name (l'.derivation.paths.map address) (h'.derivation.paths.map address) := by
  funext i j v b
  simp only [probe,left,right,Option.bind_eq_bind,Option.bind_some,read,
    LampingResidualOrigins.wire_permutation lp,LampingResidualOrigins.wire_permutation hp]

/-- The two first contractions and their residual developments end on one
    reachable graph. Either residual selection is allowed to be empty. -/
structure Joint {t : Lambda.Term} (hp : Lambda.BetaAt t p u) (hq : Lambda.BetaAt t q z) where
  dst : Lambda.Term
  left : Lambda.ParallelStep ((Lambda.singleContraction hp).residualSet [q]) u dst
  right : Lambda.ParallelStep ((Lambda.singleContraction hq).residualSet [p]) z dst
  graph : AG.ActualNet (AG.Boundary t)
  schemas : List AG.Schema
  trace : AG.GraphTrace (AG.ActualNet.initial t) graph schemas
  matching : AG.Matches graph.net (.inl ()) dst

theorem joint (closed : Lambda.Closed t) (hp : Lambda.BetaAt t p u) (hq : Lambda.BetaAt t q z) :
    Nonempty (Joint hp hq) := by
  obtain ⟨dst,left,right,_,⟨_,graph,side⟩,_⟩ := LampingProjection.current_square closed
    (.nil t) (LampingProjection.initial_family hp) (LampingProjection.initial_family hq)
  obtain ⟨schemas,tr⟩ := side.reachable
  exact ⟨⟨dst,left,right,graph,schemas,tr,side.matches⟩⟩

theorem Joint.schedules {hp : Lambda.BetaAt t p u} {hq : Lambda.BetaAt t q z} (s : Joint hp hq)
    (l : Lambda.ParallelStep ((Lambda.singleContraction hp).residualSet [q]) u s.dst)
    (h : Lambda.ParallelStep ((Lambda.singleContraction hq).residualSet [p]) z s.dst) :
    Lambda.PermEq ((Lambda.ParallelHistory.single (Lambda.singleContraction hp)).append (.single l))
      ((Lambda.ParallelHistory.single (Lambda.singleContraction hq)).append (.single h)) :=
  .moves ⟨_,_,l,h⟩

/-- A successful pair of source-cut lookups on a closed input suffices to
    construct the common observation stage, without guessing an endpoint,
    a schedule, a pairing bit, or a source normal form. -/
theorem reconcile {name : ProducerBindingTransport.Key} (ct : t.Closed) (sl : snapshot A t name.1 .dupPos = some u)
    (sr : snapshot A t name.2 .dupNeg = some z) :
    ∃ p q, cut A t name.1 .dupPos = some p ∧ cut A t name.2 .dupNeg = some q ∧
      ∃ (hp : Lambda.BetaAt (encode t) (p.map LampingProjection.direction) (encode u.erase))
        (hq : Lambda.BetaAt (encode t) (q.map LampingProjection.direction) (encode z.erase)), Nonempty (Joint hp hq) := by
  obtain ⟨p,cp,fp⟩ := Option.bind_eq_some_iff.mp sl
  obtain ⟨q,cq,fq⟩ := Option.bind_eq_some_iff.mp sr
  have hp := LampingProjection.beta_at fp
  have hq := LampingProjection.beta_at fq
  rw [FiniteSourceHistory.initial_erase] at hp hq
  exact ⟨p,q,cp,cq,hp,hq,joint ((LampingProjection.index_scoped t 0).mpr ct) hp hq⟩

theorem Joint.observations {name : ProducerBindingTransport.Key}
    {hp : Lambda.BetaAt (encode t) p (encode u.erase)} {hq : Lambda.BetaAt (encode t) q (encode z.erase)}
    (s : Joint hp hq) (sl : snapshot A t name.1 .dupPos = some u) (sr : snapshot A t name.2 .dupNeg = some z)
    (l : Lambda.ParallelStep ((Lambda.singleContraction hp).residualSet [q]) (encode u.erase) x)
    (h : Lambda.ParallelStep ((Lambda.singleContraction hq).residualSet [p]) (encode z.erase) y) :
    x = s.dst ∧ y = s.dst ∧
    probe A t name (l.paths.map address) (h.paths.map address) = probe A t name (s.left.paths.map address) (s.right.paths.map address) ∧
    ∀ i j v b ends, probe A t name (l.paths.map address) (h.paths.map address) i j v b = some ends →
      LampingProjection.AccessBinds s.graph.net (.inl ()) v b := by
  have ex := l.endpoint s.left
  have ey := h.endpoint s.right
  subst x y
  refine ⟨rfl,rfl,?_,?_⟩
  · simpa only [Lambda.ParallelHistory.single_derivation] using
      permutation sl sr (Lambda.PermEq.development l s.left) (Lambda.PermEq.development h s.right)
  intro i j v b ends hit
  simp only [probe,sl,sr,Option.bind_eq_bind,Option.bind_some] at hit
  obtain ⟨_,_,rem⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨_,positive,_⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨result,ran,eq⟩ := LampingProjection.replay_history (s := initial u.erase) l.derivation.valid
    (congrArg encode (FiniteSourceHistory.initial_erase _))
  exact read_bound _ _ ran (eq.symm ▸ s.matching) positive

end S8S10.PortOrigin.LampingPinHistories
