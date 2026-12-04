import S8S10.RepeatedBinderHistory
import S8S10.RepeatedHistoryMeeting

namespace S8S10.PortOrigin.CopyChainSource

open Source (Addr)
open Development (Mark Marked)
open RepeatedSource (initial afterOuter sharedInnerCut siteF siteX inputI markAt)
open FiniteSourceHistory (step run redexAddresses)
open RepeatedRecognition (sourceKey callKey)
open RepeatedLocalHistory (subtree shape contractumAt binder occurrence)
open RepeatedBinderHistory (Window positive window shellWindow)
open RepeatedHistoryMeeting (Seen)

/-- The x shell retained immediately after the outer beta, at its actual address. -/
def copiedShell (i : Bool) : Window :=
  (shellWindow afterOuter (positive i)).get (by cases i <;> decide)

private def noCalls (s : Marked) := (redexAddresses s).all fun p =>
  [false, true].all fun i => sourceKey s p != some (callKey i)

private theorem no_call (ok : noCalls s = true) (fired : step s p = some u)
    (key : sourceKey s p = some (callKey i)) : False := by
  have m : i ∈ [false,true] := by cases i <;> decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok p
    (FiniteSourceHistory.mem_redexAddresses.mpr ⟨u,fired⟩)) i m
  simp [key] at h

private def early := (step initial sharedInnerCut).get (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem early_no_calls : FiniteSourceHistory.check noCalls 7 early = true := by decide +kernel

/-- Factor the supplied script strictly after the original outer beta and at
    the beta which emitted this observation. Both the redex and its contractum
    are read from the global syntax at the chosen current address. -/
theorem ordered_event (seen : Seen moves i part) :
    ∃ pre cut post s t, moves = [] :: (pre ++ cut :: post) ∧
      run afterOuter pre = some s ∧ step s cut = some t ∧
      sourceKey s cut = some (callKey i) ∧ subtree s cut = some (shape i) ∧
      subtree t cut = some part ∧ contractumAt s cut = some part := by
  obtain ⟨_, recorded, member⟩ := seen
  obtain ⟨before,cut,post,s,t,eq,hr,hs,em⟩ := (FiniteSourceHistory.mem_log_iff recorded).mp member
  unfold RepeatedHistoryMeeting.emit at em
  split at em
  next key =>
    have event := RepeatedLocalHistory.event_shape (FiniteSourceHistory.reach_of_run hr) key
    have localOut := (RepeatedLocalHistory.subtree_after_step hs).symm.trans em
    cases before with
    | nil =>
      cases hr
      exact False.elim (no_call (by decide : noCalls initial = true) hs key)
    | cons p ps =>
      cases hp : step initial p with
      | none => simp [run, hp] at hr
      | some u =>
        have hm := FiniteSourceHistory.mem_redexAddresses.mpr ⟨u,hp⟩
        rw [show redexAddresses initial = [[],sharedInnerCut] by decide] at hm
        rcases List.mem_cons.mp hm with rfl | hm
        · have hu : u = afterOuter := Option.some.inj (hp.symm.trans (by rfl))
          subst u
          exact ⟨ps,cut,post,s,t,eq,by simpa [run,hp] using hr,hs,key,event,em,localOut⟩
        · have he := List.mem_singleton.mp hm
          subst p
          have hu : u = early := Option.some.inj (hp.symm.trans (by rfl))
          subst u
          have rest : run early ps = some s := by simpa [run,hp] using hr
          exact False.elim (no_call (FiniteSourceHistory.check_sound early_no_calls
            (FiniteSourceHistory.reach_of_run rest)) hs key)
  next => contradiction

/-- The first observation is present on this same successful script, even
    when its suffix has consumed one or both copies. -/
theorem first_window (seen : Seen moves i part) (k : Bool) :
    window moves (positive k) = some (copiedShell k) := by
  obtain ⟨pre,cut,post,_,_,rfl,_⟩ := ordered_event seen
  obtain ⟨_, saved, _⟩ := seen
  have legal := FiniteSourceHistory.log_legal (emit := RepeatedHistoryMeeting.emit i)
    ([] :: (pre ++ cut :: post)) initial
  rw [saved] at legal
  have next : step initial [] = some afterOuter := rfl
  simp only [run, next, Option.bind_some] at legal
  have tail := FiniteSourceHistory.log_legal (emit := RepeatedBinderHistory.emit (positive k))
    (pre ++ cut :: post) afterOuter
  rw [← legal] at tail
  obtain ⟨_, logged⟩ := Option.isSome_iff_exists.mp tail
  have birth : RepeatedBinderHistory.emit (positive k) initial [] afterOuter =
      some (copiedShell k) := by cases k <;> decide
  simp [window, FiniteSourceHistory.log, next, logged, birth]

def copiedUse (i j : Bool) : Mark := ⟨siteX j, [siteF i]⟩
def copiedBody (i : Bool) : Mark := ⟨inputI ++ [.body], [siteF i]⟩

theorem descendant_marks (seen : Seen moves i part) (j : Bool) :
    markAt part (binder j) = some (Lineage.inserted (copiedUse i j) (callKey i).object) ∧
    markAt part (occurrence j) = some (Lineage.inserted (copiedUse i j) (copiedBody i)) ∧
    Source.binderAt part.erase (occurrence j) = some (binder j) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,redex,_,out⟩ := ordered_event seen
  unfold contractumAt at out
  rw [redex] at out
  cases i <;> cases out <;> cases j <;> decide

/-- Compare the saved first-generation shell with the actual function at the
    second beta. Read the use from the former and the argument from the latter.
    Both output marks are queried on the contractum logged by that beta. -/
structure Linked (w : Window) (redex part : Marked) (i j : Bool) : Prop where
  sameFunction : subtree redex [.fn] = some w.term
  functionMark : markAt w.term [] = some (callKey i).binder
  useMark : markAt w.term (RepeatedBinderHistory.expected i j).occurrence = some (copiedUse i j)
  useOwner : Source.binderAt w.term.erase (RepeatedBinderHistory.expected i j).occurrence = some []
  argumentMark : markAt redex [.arg] = some (callKey i).object
  argumentBody : markAt redex [.arg,.body] = some (copiedBody i)
  copyBinder : markAt part (binder j) = (do
    let use ← markAt w.term (RepeatedBinderHistory.expected i j).occurrence
    return Lineage.inserted use (← markAt redex [.arg]))
  copyVariable : markAt part (occurrence j) = (do
    let use ← markAt w.term (RepeatedBinderHistory.expected i j).occurrence
    return Lineage.inserted use (← markAt redex [.arg,.body]))
  copyOwner : Source.binderAt part.erase (occurrence j) = some (binder j)

theorem linked_at_shape (seen : Seen moves i part) (j : Bool) :
    Linked (copiedShell i) (shape i) part i j := by
  obtain ⟨b,v,owner⟩ := descendant_marks seen j
  constructor
  case copyOwner => exact owner
  case copyBinder => rw [b]; cases i <;> cases j <;> decide
  case copyVariable => rw [v]; cases i <;> cases j <;> decide
  all_goals cases i <;> cases j <;> decide

theorem source_chain (seen : Seen moves i part) (j : Bool) :
    ∃ pre cut post s t redex w, moves = [] :: (pre ++ cut :: post) ∧
      window moves (positive i) = some w ∧ run afterOuter pre = some s ∧
      step s cut = some t ∧ sourceKey s cut = some (callKey i) ∧ subtree s cut = some redex ∧
      subtree t cut = some part ∧ Linked w redex part i j := by
  obtain ⟨pre,cut,post,s,t,eq,hr,hs,key,redex,out,_⟩ := ordered_event seen
  exact ⟨pre,cut,post,s,t,shape i,copiedShell i,eq,first_window seen i,hr,hs,key,redex,out,
    linked_at_shape seen j⟩

/-- Reverse which call contracts first. Both scripts stop with both local
    applications I I still present. -/
def movesInOrder (rightFirst : Bool) : List Addr :=
  let first := RepeatedSource.innerAfter rightFirst
  let second := RepeatedSource.innerAfter (!rightFirst)
  [[],first,first,second,second]

theorem opposite_orders (rightFirst i : Bool) :
    ∃ part, Seen (movesInOrder rightFirst) i part ∧
      ∀ j, Linked (copiedShell i) (shape i) part i j := by
  let part := (contractumAt (shape i) []).get (by cases i <;> decide)
  have seen : Seen (movesInOrder rightFirst) i part := by
    refine ⟨[part],?_,List.mem_singleton_self _⟩
    cases rightFirst <;> cases i <;> decide
  exact ⟨part,seen,linked_at_shape seen⟩

end S8S10.PortOrigin.CopyChainSource
