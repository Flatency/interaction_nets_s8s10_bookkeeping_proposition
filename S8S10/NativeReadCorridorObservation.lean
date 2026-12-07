import S8S10.NativeReadCorridorTransfer
import S8S10.NativeKeyedCursorInverse

/-! A corridor simulation preserves a finite observation, not just the
erased term read at a root. The entrance to a kept observation may move. -/
namespace S8S10.PortOrigin.NativeReadCorridorObservation
open NativeReadCorridorTransfer (Cursor Move Skip Children)
open NativeKeyedCursorInverse (Child)

variable {K : Type u} {old new : Move K}

def Visible : Readback.View → Prop
  | .follow _ => False
  | _ => True

/-- The first observation of one designated view on a requested syntax path.
Retained lambda frames are listed outermost first; the arriving context is
recorded before inspection of the view. -/
inductive Visit (m : Move K) (target : Readback.View) :
    Nat → Cursor K → List Branch → List Nat → Cursor K → Prop where
  | here (hit : (m cur.1 cur.2).1 = target) :
      Visit m target 0 cur [] [] cur
  | step (move : m cur.1 cur.2 = (v,next)) (keep : v ≠ target)
      (child : Child v e p f) (tail : Visit m target n (e,next) q h cut) :
      Visit m target (n+1) cur (p++q) (f++h) cut

private theorem follow_ne (visible : Visible target) : Readback.View.follow e ≠ target := by
  rintro rfl
  exact visible

theorem Visit.through (visible : Visible target)
    (walk : Skip m n cur mid) (visit : Visit m target k mid p f cut) :
    Visit m target (k+n) cur p f cut := by
  induction walk with
  | nil => exact visit
  | next mv rest ih =>
    simpa only [Nat.add_succ,Prod.eta] using
      (Visit.step mv (follow_ne visible) Child.follow (ih visit))

private theorem Visit.consume (visible : Visible target)
    (walk : Skip m n cur mid) (visit : Visit m target k cur p f cut) :
    ∃ j, k = j+n ∧ Visit m target j mid p f cut := by
  induction walk generalizing k p f with
  | nil => exact ⟨k,rfl,visit⟩
  | next mv rest ih =>
    cases visit with
    | here hit => rw [mv] at hit; exact (follow_ne visible hit).elim
    | step step _ child tail =>
      have eq := Prod.mk.inj (mv.symm.trans step)
      obtain ⟨view,st⟩ := eq
      cases view
      cases st
      cases child
      obtain ⟨q,eq,visit⟩ := ih (by simpa only [Prod.eta] using tail)
      exact ⟨q,by omega,visit⟩

private theorem valid_child (child : Child v e p f) (valid : Children ok v) : ok e := by
  cases child
  · exact valid
  · exact valid.1
  · exact valid.2
  · exact valid

/-- The skipped corridor must also restore the entering stack. This is
stronger than equality of the two kept moves after inspection. -/
def StackLayers (old new : Move K) (ok : Endpoint → Prop) : Prop :=
  ∀ e ctx, ok e →
    ∃ n p, Skip old n (e,ctx) (p,ctx) ∧
      old p ctx = new e ctx ∧ Children ok (new e ctx).1

/-- Contract the transparent corridors while retaining syntax choices,
physical lambda frame owners, and the full context at the observation. -/
theorem forward (layers : StackLayers old new ok) (visible : Visible target)
    (root : ok e) (visit : Visit old target k (e,st) p f (q,out)) :
    ∃ j d, Visit new target j (e,st) p f (d,out) := by
  induction k using Nat.strongRecOn generalizing e st p f with
  | ind k ih =>
    obtain ⟨n,mid,walk,same,valid⟩ := layers e st root
    obtain ⟨m,eq,oldVisit⟩ := visit.consume visible walk
    cases oldVisit with
    | here hit => exact ⟨_,_,.here ((congrArg Prod.fst same).symm.trans hit)⟩
    | step move keep child tail =>
      have step := same.symm.trans move
      rw [step] at valid
      obtain ⟨j,d,rest⟩ := ih _ (by omega) (valid_child child valid) tail
      exact ⟨_,d,.step step keep child rest⟩

/-- Expand the proof-side observation through actual old corridors.
No success of a whole read on either graph is a premise. -/
theorem backward (layers : StackLayers old new ok) (visible : Visible target)
    (root : ok e) (visit : Visit new target k (e,st) p f (q,out)) :
    ∃ j d, Visit old target j (e,st) p f (d,out) := by
  suffices aux : ∀ {cur cut : Cursor K} {m p f}, ok cur.1 →
      Visit new target m cur p f cut →
      ∃ j d, Visit old target j cur p f (d,cut.2) from aux root visit
  intro cur cut m p f valid seen
  induction seen with
  | here hit =>
    obtain ⟨n,mid,walk,same,_⟩ := layers _ _ valid
    exact ⟨_,_,(Visit.here ((congrArg Prod.fst same).trans hit)).through visible walk⟩
  | step move keep child tail ih =>
    obtain ⟨n,mid,walk,same,children⟩ := layers _ _ valid
    rw [move] at children
    obtain ⟨j,d,last⟩ := ih (valid_child child children)
    exact ⟨_,d,(Visit.step (same.trans move) keep child last).through visible walk⟩

theorem iff_visit (layers : StackLayers old new ok) (visible : Visible target) (root : ok e) :
    (∃ k q, Visit old target k (e,st) p f (q,out)) ↔
    (∃ k q, Visit new target k (e,st) p f (q,out)) :=
  ⟨fun ⟨_,_,v⟩ => forward layers visible root v, fun ⟨_,_,v⟩ => backward layers visible root v⟩

end S8S10.PortOrigin.NativeReadCorridorObservation
