import S8S10.CheckpointPortDescendants
import S8S10.RepeatedRecognitionWitness
import S8S10.HistoryWireExample

namespace S8S10.PortOrigin.CheckpointCopySites

open Source (Addr)
open Development (Mark Marked)
open RepeatedRecognition (CopyKey sourceKey callKey birthKey Exposes)
open CheckpointPortDescendants (ancestor)
open FiniteSourceHistory (run step initial redexAddresses)
open LampingResidualOrigins (parent originAt)
open LampingProjection (encode address direction)

def operands (s image : Marked) (p : Addr) : Option CopyKey := do
  return ⟨(← parent s image (p ++ [.arg])).2,(← parent s image (p ++ [.fn])).2⟩

/-- Inspect both consumed operands of every live source beta from the chosen
    earlier snapshot. Multiple genuine residuals are deliberately retained. -/
def cuts (s : Marked) (xs : List Addr) (key : CopyKey) : Option (List Addr) := do
  let image ← run (initial s.erase) xs
  return (redexAddresses (initial image.erase)).filter fun p => operands s image p == some key

private theorem step_transfer (eq : s.erase = u.erase) (hit : step s p = some v) : ∃ w, step u p = some w := by
  have beta := LampingProjection.beta_at hit
  rw [eq] at beta
  obtain ⟨w,atW,_⟩ := LampingProjection.step_of_beta_at beta
  have back (q : Addr) : address (q.map direction) = q := by
    induction q with
    | nil => rfl
    | cons d q ih => cases d <;> exact congrArg (_ :: ·) ih
  exact ⟨w,back p ▸ atW⟩

theorem cuts_iff (ran : run s xs = some u) (got : cuts s xs key = some ps) :
    p ∈ ps ↔ (∃ w, step u p = some w) ∧ ancestor s xs (p ++ [.arg]) = some key.object ∧
      ancestor s xs (p ++ [.fn]) = some key.binder := by
  obtain ⟨image,go,er⟩ := CheckpointPortDescendants.replay ran
  simp [cuts,go] at got
  subst ps
  rw [List.mem_filter,beq_iff_eq,FiniteSourceHistory.mem_redexAddresses]
  have eq := (FiniteSourceHistory.initial_erase image.erase).trans er
  have steps : (∃ w, step (initial image.erase) p = some w) ↔ ∃ w, step u p = some w := by
    exact ⟨fun ⟨_,h⟩ => step_transfer eq h,fun ⟨_,h⟩ => step_transfer eq.symm h⟩
  rw [steps]
  apply and_congr_right
  intro _
  cases key with | mk obj lam =>
    cases h : parent s image (p ++ [.arg]) <;> cases k : parent s image (p ++ [.fn]) <;>
      simp [ancestor,operands,go,h,k,bind,Option.bind]

theorem disjoint (one : cuts s xs left = some as_) (two : cuts s xs right = some bs) (ran : run s xs = some u)
    (a : p ∈ as_) (b : p ∈ bs) : left = right := by
  obtain ⟨_,obj,lam⟩ := (cuts_iff ran one).mp a
  obtain ⟨_,obj',lam'⟩ := (cuts_iff ran two).mp b
  cases left; cases right; congr <;> first | exact Option.some.inj (obj.symm.trans obj') | exact Option.some.inj (lam.symm.trans lam')

theorem permuted {l r : Lamping.Lambda.ParallelHistory (encode s.erase) dst} (perm : Lamping.Lambda.PermEq l r) :
    cuts s (l.derivation.paths.map address) key = cuts s (r.derivation.paths.map address) key := by
  obtain ⟨a,b,one,two,ar,br,orig⟩ := LampingResidualOrigins.permutation (s := initial s.erase) perm
    (congrArg encode (FiniteSourceHistory.initial_erase _))
  have eq := LampingProjection.encode_injective (ar.trans br.symm)
  simp [cuts,one,two,eq,operands,parent,orig]

/-- Connect an exposed native birth to these two input marks. This wrapper
    uses the repeated-call producer decoder; `cuts` needs only the two marks. -/
def fromNative (s : Marked) (xs : List Addr) (r : RefState) (p n : Nat) :=
  (birthKey r.past p n).bind (cuts s xs)

theorem calls_disjoint (one : Exposes r p n i) (two : Exposes q p' n' j)
    (ran : run s xs = some u) (a : fromNative s xs r p n = some as_) (b : fromNative s xs q p' n' = some bs)
    (mem : v ∈ as_) (mem' : v ∈ bs) : i = j := by
  simp only [fromNative,one.2,two.2,Option.bind_some] at a b
  exact RepeatedRecognition.callKey_injective (disjoint a b ran mem mem')

/-- In the actual repeated-call program the outer substitution has made two
    copies. Contracting the independent call shell before looking up these
    operands changes one cut's address. Both pairs still select their own cut. -/
theorem native_cuts (site : Exposes r p n i) (first : Bool) :
    fromNative RepeatedSource.afterOuter [RepeatedSource.innerAfter first] r p n =
      some [RepeatedSource.innerAfter i ++ (if i = first then [] else [.fn,.body])] := by
  simp only [fromNative,site.2,Option.bind_some]
  cases first <;> cases i <;> decide +kernel

/-- At the earlier source checkpoint a single pair can have multiple live
    residuals. The two actual dynamic pairs at the next checkpoint separate.
    Choosing the first cut from the earlier list would lose a real beta. -/
theorem before_and_after_split :
    let t := HistoryWireExample.term
    let old := (sourceKey (initial t) [.arg,.body]).get (by decide)
    let atMid (side : Bool) := (sourceKey HistoryWireExample.mid (HistoryWireExample.target side)).get (by cases side <;> decide)
    cuts (initial t) [[]] old = some [HistoryWireExample.target false,HistoryWireExample.target true] ∧
      atMid false ≠ atMid true ∧ (atMid false).object.origin = (atMid true).object.origin ∧
      (atMid false).binder.origin = (atMid true).binder.origin ∧
      ∀ i, cuts HistoryWireExample.mid [] (atMid i) = some [HistoryWireExample.target i] := by
  exact ⟨rfl,by decide,rfl,rfl,fun i => by cases i <;> decide⟩

end S8S10.PortOrigin.CheckpointCopySites
