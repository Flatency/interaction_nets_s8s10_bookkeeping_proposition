import S8S10.OpenAllHistorySchedules
import S8S10.SocketHistoryLexical
import S8S10.LexicalSubterm

namespace S8S10.PortOrigin.OpenHistoryWire

open Source (Addr openSource)
open FiniteSourceHistory (run step Reach)
open Development (Marked Mark)
open OpenLocalHistory (Window window initial shellWindow watch)
open OpenEncounterHistory (Encounter)

theorem window_prefix (hit : window xs i = some w) :
    ∃ ps rest s, xs = ps ++ rest ∧ run initial ps = some s ∧ shellWindow s i = some w := by
  have saved {a : Marked} {moves : List Addr} (h : watch a i moves = some (some w)) :
      ∃ ps rest s, moves = ps ++ rest ∧ run a ps = some s ∧ shellWindow s i = some w := by
    induction moves generalizing a with
    | nil => cases h
    | cons p moves ih =>
      obtain ⟨u,fire,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨later,tail,h⟩ := Option.bind_eq_some_iff.mp h
      have next (eq : later = some w) := ih (tail.trans (congrArg some eq))
      have lift (old : ∃ ps rest s, moves = ps ++ rest ∧ run u ps = some s ∧ shellWindow s i = some w) :
          ∃ ps rest s, p :: moves = ps ++ rest ∧ run a ps = some s ∧ shellWindow s i = some w := by
        obtain ⟨ps,rest,s,rfl,ran,found⟩ := old
        exact ⟨p :: ps,rest,s,rfl,by simp [run,fire,ran],found⟩
      cases birth : OpenLocalHistory.birth a p i with
      | false => exact lift (next (by simpa [birth] using h))
      | true =>
        cases exposed : shellWindow u i with
        | none => exact lift (next (by simpa [birth,exposed] using h))
        | some v =>
          obtain rfl : v = w := by simpa [birth,exposed] using h
          exact ⟨[p],moves,u,rfl,by simp [run,fire],exposed⟩
  apply saved
  cases eq : watch initial i xs with
  | none => simp [window,eq] at hit
  | some opt => exact congrArg some (by simpa [window,eq] using hit)

private theorem in_source (win : window xs i = some w) (bound : Source.binderAt w.term.erase v = some b)
    (leaf : RepeatedSource.markAt w.term v = some x) (owner : RepeatedSource.markAt w.term b = some y) :
    ∃ ps rest s, xs = ps ++ rest ∧ run initial ps = some s ∧
      Source.binderAt s.erase (w.atPath ++ v) = some (w.atPath ++ b) ∧
      RepeatedSource.markAt s (w.atPath ++ v) = some x ∧ RepeatedSource.markAt s (w.atPath ++ b) = some y := by
  obtain ⟨ps,rest,s,split,ran,found⟩ := window_prefix win
  exact ⟨ps,rest,s,split,ran,LexicalSubterm.marked_under (OpenLocalHistory.shellWindow_subtree found) bound leaf owner⟩

private theorem residual (cell : OpenResidualHistories.table g pair scripts i j = some ws) (mem : z ∈ ws) :
    ∃ side w v b, window (scripts side) side = some w ∧ Source.binderAt w.term.erase v = some b ∧
      RepeatedSource.markAt w.term v = some z.1 ∧ RepeatedSource.markAt w.term b = some z.2 := by
  obtain ⟨⟨a,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp cell
  obtain ⟨⟨x,y⟩,leaf,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,b⟩,_,eq⟩ := Option.bind_eq_some_iff.mp h
  by_cases same : y = b
  · subst b
    cases eq
    obtain rfl : z = (x,y) := by simpa using mem
    obtain ⟨w,hit,result⟩ := Option.bind_eq_some_iff.mp leaf
    unfold OpenResidualHistories.endpoint at result
    split at result <;> try contradiction
    obtain ⟨b,bind,rest⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨m,hx,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨n,hy,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    exact ⟨_,w,_,b,hit,bind,hx,hy⟩
  · simp [same] at eq
    subst ws
    contradiction

/-- A nonempty entry has a witness in a whole lambda term. The source
    history is a prefix of one supplied script, with at most one additional
    beta for a socket observed through its substitution. -/
theorem lexical (plan : Encounter) (cell : plan.read g pair scripts i j = some ws) (mem : z ∈ ws) :
    ∃ side ps rest extra s v b, scripts side = ps ++ rest ∧ extra.length ≤ 1 ∧
      run initial (ps ++ extra) = some s ∧ Source.binderAt s.erase v = some b ∧
      RepeatedSource.markAt s v = some z.1 ∧ RepeatedSource.markAt s b = some z.2 := by
  cases plan with
  | socket site =>
    obtain ⟨ps,rest,cut,u,v,b,split,ran,h⟩ := SocketHistoryLexical.source_wire site cell mem
    exact ⟨i,ps,rest,[cut],u,v,b,split,Nat.le_refl 1,ran,h⟩
  | column | front _ =>
    have labels : ∃ side w v b, window (scripts side) side = some w ∧ Source.binderAt w.term.erase v = some b ∧
        RepeatedSource.markAt w.term v = some z.1 ∧ RepeatedSource.markAt w.term b = some z.2 := by
      first | exact residual cell mem | exact OpenWindowFronts.lexical cell mem
    obtain ⟨side,w,v,b,win,bound,leaf,owner⟩ := labels
    obtain ⟨ps,rest,s,split,ran,h⟩ := in_source win bound leaf owner
    exact ⟨side,ps,rest,[],s,_,_,split,by decide,by simpa using ran,h⟩

end S8S10.PortOrigin.OpenHistoryWire
