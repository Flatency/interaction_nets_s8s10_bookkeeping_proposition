import S8S10.GroupedCopyHistory
import S8S10.RepeatedLocalHistory

namespace S8S10.PortOrigin.GroupedRequestOrigins

open Development (Mark Marked)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)
open Source (Addr)

private theorem mark_in_subtree (t : Marked) (cut p : Addr) (found : subtree t cut = some b) :
    markAt t (cut ++ p) = markAt b p := by
  induction cut generalizing t with
  | nil =>
    have eq : t = b := by simpa [subtree] using found
    cases eq
    rfl
  | cons edge cut ih =>
    cases t <;> cases edge <;> first | exact ih _ found | cases found

/-- Read the input variable at its *current* address. The test crosses any
    intervening binders before deciding whether the beta substitutes here. -/
def inputUse (body : Marked) (v : Addr) : Option Mark := do
  guard (Source.subtermAt body.erase v == some (.var (v.count .body)))
  markAt body v

theorem mark_after_beta {s t body actual : Marked} {cut v inner : Addr}
    (fired : FiniteSourceHistory.step s cut = some t)
    (redex : subtree s cut = some (.app appMark (.lam owner body) actual))
    (used : inputUse body v = some use) (observed : markAt actual inner = some old) :
    markAt t (cut ++ (v ++ inner)) = some (Lineage.inserted use old) := by
  have here := RepeatedLocalHistory.subtree_after_step fired
  simp [RepeatedLocalHistory.contractumAt,redex] at here
  rw [mark_in_subtree _ _ _ here]
  unfold inputUse at used
  by_cases varAt : Source.subtermAt body.erase v = some (.var (v.count .body))
  · have tag : markAt body v = some use := by simpa [varAt,guard] using used
    simp [Development.mark_after_inst body actual v inner use varAt tag,observed,Lineage.inserted,List.append_assoc]
  · simp [varAt,guard] at used
    cases used

/-- A single source beta inserts at every bound use in this finite list.
    Both order and multiplicity in the resulting list are preserved. -/
theorem group_after_beta {s t body actual : Marked} {cut inner : Addr} {positions : List Addr} {uses : List Mark}
    (fired : FiniteSourceHistory.step s cut = some t)
    (redex : subtree s cut = some (.app appMark (.lam owner body) actual))
    (used : positions.mapM (inputUse body) = some uses) (observed : markAt actual inner = some old) :
    positions.mapM (fun v => markAt t (cut ++ (v ++ inner))) =
      some (uses.map (fun u => Lineage.inserted u old)) := by
  induction positions generalizing uses with
  | nil => cases used; rfl
  | cons v vs ih =>
    simp only [List.mapM_cons] at used ⊢
    obtain ⟨u,hu,rest⟩ := Option.bind_eq_some_iff.mp used
    obtain ⟨us,hus,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [mark_after_beta fired redex hu observed,ih hus]

/-- Couple a physical copy to an actual source beta using pre-step marks
    only. The owner and effective actual each represent one dynamic source
    occurrence; the selected branch may contain arbitrarily many uses. -/
theorem copy_agrees_with_beta (q : Request) (branch : Bool) (object : History) {positions : List Addr}
    {s t body actual : Marked} {cut inner : Addr}
    (fired : FiniteSourceHistory.step s cut = some t)
    (redex : subtree s cut = some (.app appMark (.lam owner body) actual))
    (requestOrigin : q.owner.marks = [owner])
    (actualOrigin : (q.copyBase object).marks = [old])
    (input : positions.mapM (inputUse body) =
      some ((q.uses.get branch).map (fun path => (⟨path,owner.copies⟩ : Mark))))
    (observed : markAt actual inner = some old) :
    positions.mapM (fun v => markAt t (cut ++ (v ++ inner))) =
      some ((q.through branch object).marks) := by
  rw [through_marks_single q branch requestOrigin actualOrigin]
  simpa only [List.map_map,Function.comp_def] using group_after_beta fired redex input observed

end S8S10.PortOrigin.GroupedRequestOrigins
