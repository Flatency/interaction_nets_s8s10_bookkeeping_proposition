import S8S10.GroupedSocketTotality
import S8S10.SurvivingPortBindings

namespace S8S10.PortOrigin.GroupedWindowRetention

open GroupedLambdaSockets (At reports)
open FiniteSourceHistory (initial run addresses)
open Development (Mark Marked)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open Source (Addr binderAt)
open LambdaSocketRows (Row now)
open VariablePortReference (owner)

theorem append (seen : reports At t g k xs w) (legal : run (initial t) (xs ++ more) = some end_) :
    reports At t g k (xs ++ more) w := by
  obtain ⟨tickets,a,_,native,_,each,eq⟩ := seen
  refine ⟨tickets,a,end_,native,legal,fun i => ?_,eq⟩
  obtain ⟨pre,rest,s,rs,split_,go,loc,hit⟩ := each i
  exact ⟨pre,rest ++ more,s,rs,by simp [split_],go,loc,hit⟩

/-- A variable on the socket and its lexical binder both occur inside the
    retained subtree. This test never compares the binder to the row label. -/
def inside (part : Marked) (x : Mark) := (addresses part).any fun v =>
  markAt part v == some x && ((binderAt part.erase v).bind (markAt part)).isSome

theorem local_edge (ok : inside part x = true) :
    ∃ v b y, markAt part v = some x ∧ binderAt part.erase v = some b ∧ markAt part b = some y := by
  obtain ⟨v,_,ok⟩ := List.any_eq_true.mp ok
  obtain ⟨named,bound⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨y,by_⟩ := Option.isSome_iff_exists.mp bound
  obtain ⟨b,atB,atY⟩ := Option.bind_eq_some_iff.mp by_
  exact ⟨v,b,y,beq_iff_eq.mp named,atB,atY⟩

def localRows (part : Marked) (rows : List Row) := rows.all fun r => r.queries.all.all (inside part)

theorem keep (go : run (initial t) ps = some s) (more : run (initial t') qs = some u)
    (before : subtree s p = some part) (next : subtree u q = some part) (local_ : localRows part rs = true) :
    GroupedLambdaSockets.read rs s = GroupedLambdaSockets.read rs u := by
  have on (r : Row) (mem : r ∈ rs) : now r s = now r u := by
    have each := List.all_eq_true.mp local_ r mem
    have equal (x : Mark) (m : x ∈ r.queries.all) : owner s x = owner u x := by
      obtain ⟨v,b,y,leaf,edge,bound⟩ := local_edge (List.all_eq_true.mp each x m)
      have wire {term : Term} {xs : List Addr} {u : Marked} {p : Addr} (ran : run (initial term) xs = some u) (site : subtree u p = some part) : owner u x = some y := by
        obtain ⟨lex,atV,atB⟩ := LexicalSubterm.marked_under site edge leaf bound
        exact (VariablePortReference.owner_iff ran).mpr ⟨_,_,atV,atB,lex⟩
      exact (wire go before).trans (wire more next).symm
    simp only [now,SurvivingMarkedWires.observe_congr equal]
  unfold GroupedLambdaSockets.read
  suffices ∀ ls : List Row, (∀ r ∈ ls, now r s = now r u) → ls.mapM (now · s) = ls.mapM (now · u) from this rs on
  intro ls
  induction ls with
  | nil => exact fun _ => rfl
  | cons r ls ih =>
    intro all
    simp only [List.mapM_cons,all _ (.head _),ih (fun _ m => all _ (.tail _ m))]

end S8S10.PortOrigin.GroupedWindowRetention
