import S8S10.SourceDisjointHistory
import S8S10.SourceHistoryPrefix
import S8S10.RepeatedHistoryMeeting

namespace S8S10.PortOrigin.SourceEventExchange

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (step run log)
open RepeatedLocalHistory (subtree)
open SourceDisjointHistory (Apart)

/-- The event observes the marked redex before and after its own contraction
    at the same address. No information from the other active redex is read. -/
def event (read : Addr → Marked → Marked → Option α) (s : Marked) (p : Addr) (u : Marked) := do
  read p (← subtree s p) (← subtree u p)

/-- Swap an adjacent pair of independent addresses anywhere in a finite
    source script. No assumption on legality of the permuted script. -/
inductive Swap : List Addr → List Addr → Prop where
  | adjacent (apart : Apart p q) (tail : List Addr) : Swap (p :: q :: tail) (q :: p :: tail)
  | later (p : Addr) (swap : Swap xs ys) : Swap (p :: xs) (p :: ys)

inductive Exchanges : List Addr → List Addr → Prop where
  | refl (xs : List Addr) : Exchanges xs xs
  | next (prev : Exchanges xs ys) (swap : Swap ys zs) : Exchanges xs zs

variable {read : Addr → Marked → Marked → Option α}

theorem swap_log (swap : Swap xs ys) (path : run s xs = some t) (left : log (event read) s xs = some es) :
    run s ys = some t ∧ ∃ fs, log (event read) s ys = some fs ∧ es.Perm fs := by
  induction swap generalizing s es with
  | @adjacent p q apart tail =>
    obtain ⟨a,first,rest⟩ := Option.bind_eq_some_iff.mp path
    obtain ⟨u,second,ending⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨b,early,late⟩ := SourceDisjointHistory.move_before (moves := [p])
      (fun a mem => List.mem_singleton.mp mem ▸ apart) (by simpa [run] using first) second
    have finish : step b p = some u := by simpa [run] using late
    have leg : (log (event read) u tail).isSome = true := (FiniteSourceHistory.log_legal (emit := event read) tail u).trans (by simp [ending])
    obtain ⟨hs,h⟩ := Option.isSome_iff_exists.mp leg
    have other : Apart q p := ⟨apart.2,apart.1⟩
    have lp : event read b p u = event read s p a := by
      simp only [event,SourceDisjointHistory.step_subtree other early,SourceDisjointHistory.step_subtree other second]
    have rq : event read a q u = event read s q b := by
      simp only [event,SourceDisjointHistory.step_subtree apart first,SourceDisjointHistory.step_subtree apart finish]
    simp [log,first,second,h,rq] at left
    subst es
    refine ⟨by simp [run,early,finish,ending],(event read s q b).toList ++ ((event read s p a).toList ++ hs),
      by simp [log,early,finish,lp,h],?_⟩
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁ := (event read s p a).toList) (l₂ := (event read s q b).toList)).append_right hs)
  | @later xs ys p swap ih =>
    obtain ⟨u,fire,rest⟩ := Option.bind_eq_some_iff.mp path
    obtain ⟨ls,h⟩ := Option.isSome_iff_exists.mp ((FiniteSourceHistory.log_legal (emit := event read) xs u).trans (by simp [rest]))
    simp [log,fire,h] at left
    subst es
    obtain ⟨end_,fs,logRight,perm⟩ := ih rest h
    exact ⟨by simp [run,fire,end_],_,by simp [log,fire,logRight],perm.append_left _⟩

theorem exchange_log (swaps : Exchanges xs ys) (path : run s xs = some t)
    (left : log (event read) s xs = some es) :
    run s ys = some t ∧ ∃ fs, log (event read) s ys = some fs ∧ es.Perm fs := by
  induction swaps with
  | refl => exact ⟨path,_,left,.refl _⟩
  | next _ move ih =>
    obtain ⟨runMid,ms,readMid,perm⟩ := ih
    obtain ⟨runEnd,fs,logged,next⟩ := swap_log move runMid readMid
    exact ⟨runEnd,fs,logged,perm.trans next⟩

private theorem key_at (s : Marked) (p : Addr) :
    RepeatedRecognition.sourceKey s p =
      (subtree s p).bind (fun localTerm => RepeatedRecognition.sourceKey localTerm []) := by
  induction p generalizing s with
  | nil => simp [subtree]
  | cons d ps ih =>
    cases s <;> cases d <;> first | rfl | exact ih _

private def contractum (call : Bool) (_ : Addr) (before after : Marked) : Option Marked :=
  if RepeatedRecognition.sourceKey before [] = some (RepeatedRecognition.callKey call) then some after else none

private theorem repeated_event (call : Bool) : RepeatedHistoryMeeting.emit call = event (contractum call) := by
  funext s p u
  simp only [RepeatedHistoryMeeting.emit,key_at s p,event]
  cases subtree s p with
  | none => simp
  | some b =>
    cases subtree u p <;> simp [contractum] <;> split <;> rfl

theorem Exchanges.symm (h : Exchanges xs ys) : Exchanges ys xs := by
  have one {a b} (move : Swap a b) : Swap b a := by
    induction move with
    | adjacent apart tail => exact .adjacent ⟨apart.2,apart.1⟩ tail
    | later p _ ih => exact .later p ih
  have transitive {a b c} (l : Exchanges a b) (r : Exchanges b c) : Exchanges a c := by
    induction r with
    | refl => exact l
    | next _ last ih => exact .next ih last
  induction h with
  | refl => exact .refl _
  | next _ last ih => exact transitive (.next (.refl _) (one last)) ih

/-- The same saved contractum, with every copied mark, survives finite
    exchanges of disjoint source redexes. Only the first script needs a
    witness. A subsequent contraction may already have erased the shell. -/
theorem repeated_seen (swaps : Exchanges xs ys) :
    RepeatedHistoryMeeting.Seen xs call part ↔ RepeatedHistoryMeeting.Seen ys call part := by
  have forward {a b} (h : Exchanges a b) (seen : RepeatedHistoryMeeting.Seen a call part) :
      RepeatedHistoryMeeting.Seen b call part := by
    obtain ⟨ls,logged,mem⟩ := seen
    obtain ⟨t,legal⟩ := Option.isSome_iff_exists.mp
      ((FiniteSourceHistory.log_legal _ _).symm.trans (show (log _ _ _).isSome = true by rw [logged]; rfl))
    rw [repeated_event] at logged
    obtain ⟨_,out,found,perm⟩ := exchange_log h legal logged
    exact ⟨out,repeated_event call ▸ found,perm.mem_iff.mp mem⟩
  exact ⟨forward swaps,forward swaps.symm⟩

/-- Two arbitrary native prefixes may identify the same dynamic call.
    Source evidence for one order suffices to recover exactly its four
    physical port lists in the exchanged order. -/
theorem repeated_ports (swaps : Exchanges xs ys) (seen : RepeatedHistoryMeeting.Seen xs call part)
    (left : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (right : Schedule.Steps (RefStep o') k' RepeatedTrace.initial r')
    (pair : RepeatedRecognition.Exposes r p n call) (other : RepeatedRecognition.Exposes r' p' n' call) :
    RepeatedHistoryMeeting.Seen ys call part ∧
    RepeatedHistoryMeeting.probe part r p n = RepeatedHistoryMeeting.probe part r' p' n' ∧
    ∀ d, PreservesBinding (RepeatedHistoryMeeting.binding part r' p' n') d ↔ d = true := by
  have moved := (repeated_seen swaps).mp seen
  exact ⟨moved,funext fun i => funext fun j =>
    RepeatedHistoryMeeting.same_wires left right pair other seen moved i j,
    RepeatedHistoryMeeting.requires_ann right other moved⟩

end S8S10.PortOrigin.SourceEventExchange
