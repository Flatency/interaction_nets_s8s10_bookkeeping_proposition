import S8S10.PortHistoryAncestry

namespace S8S10.PortOrigin.PortHistory

open Source (Addr binderAt)
open FiniteSourceHistory (initial run)
open RepeatedSource (markAt)
open CheckpointPortDescendants (edge)
open LampingProjection (encode address)
open EagerBodySources (parents)

/-- Read a concrete source address and its binder in one of the four cells. -/
def Table.atBinding (m : Table) (s : Development.Marked) (i j : Bool) (v a : Addr) : Prop :=
  binderAt s.erase v = some a ∧ ∃ x b, markAt s v = some x ∧ markAt s a = some b ∧ (x,b) ∈ m.wires i j

/-- Follow saved port wires through the suffix using upstream residual
    ancestry. No present-day tickets or port decisions enter this test. -/
def History.carried (h : History t q ps s) (ds : List Addr) (i side : Bool) (v a : Addr) : Prop :=
  ∃ x b, (x,b) ∈ (h.read (sourceRead t)).wires i side ∧ edge s ds x b v a

private theorem parents_iff (h : History t q ps s) (leg : run s ds = some u)
    (leaf : markAt u v = some x) (lam : markAt u a = some b) (lex : binderAt u.erase v = some a) :
    parents s (x,b) = some (y,c) ↔ edge s ds y c v a := by
  rw [CheckpointPortDescendants.edge_iff leg]
  simp [parents,CheckpointCopyWords.same_ancestor h.legal leg leaf,CheckpointCopyWords.same_ancestor h.legal leg lam,lex,
    Option.bind_eq_some_iff]

/-- All earlier port constraints enter a new cell through one residual
    relation on the original pair of endpoints. -/
theorem History.crossed (h : History t q ps s) (leg : run s ds = some u) :
    ((h.cross side w leg).read (sourceRead t)).atBinding u i j v a ↔
      (w.source t u).atBinding u i j v a ∧ h.carried ds i side v a := by
  constructor
  · rintro ⟨lex,x,b,mx,mb,seen⟩
    obtain ⟨now_,⟨y,c⟩,parents_,old⟩ := Table.extend_mem.mp seen
    exact ⟨⟨lex,x,b,mx,mb,now_⟩,y,c,old,(parents_iff h leg mx mb lex).mp parents_⟩
  · rintro ⟨⟨lex,x,b,mx,mb,now_⟩,y,c,old,res⟩
    exact ⟨lex,x,b,mx,mb,Table.extend_mem.mpr ⟨now_,(y,c),(parents_iff h leg mx mb lex).mpr res,old⟩⟩

/-- Flatency's permutation equivalence gives equality of every saved
    binding at every address, for any length of positive-COMM history.
    Intermediate marked trees and reduction lists need not be identical. -/
theorem History.carried_permuted (h : History t q ps s)
    {l r : Lamping.Lambda.ParallelHistory (encode s.erase) dst} (perm : Lamping.Lambda.PermEq l r) :
    h.carried (l.derivation.paths.map address) = h.carried (r.derivation.paths.map address) := by
  funext i side v a
  simp only [carried,CheckpointPortDescendants.permuted perm]

/-- Exact scope of permutation invariance. Earlier columns agree without
    hypotheses on the new producer view. The new window can affect the
    answer only for a variable/binder pair surviving the common old scope. -/
theorem History.after_permutation (h : History t q ps s)
    {l r : Lamping.Lambda.ParallelHistory (encode s.erase) dst} (perm : Lamping.Lambda.PermEq l r)
    (left : run s (l.derivation.paths.map address) = some u)
    (right : run s (r.derivation.paths.map address) = some z) :
    ((((h.cross side w left).read (sourceRead t)).atBinding u i j v a) ↔
      (((h.cross side w right).read (sourceRead t)).atBinding z i j v a)) ↔
      (h.carried (l.derivation.paths.map address) i side v a →
        ((w.source t u).atBinding u i j v a ↔ (w.source t z).atBinding z i j v a)) := by
  rw [h.crossed left,h.crossed right,← h.carried_permuted perm]
  constructor
  · intro eq common
    exact ⟨fun a => (eq.mp ⟨a,common⟩).1,fun b => (eq.mpr ⟨b,common⟩).1⟩
  · exact fun conditional => ⟨fun ⟨a,c⟩ => ⟨(conditional c).mp a,c⟩,fun ⟨b,c⟩ => ⟨(conditional c).mpr b,c⟩⟩

end S8S10.PortOrigin.PortHistory
