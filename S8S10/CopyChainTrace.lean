import S8S10.FanChainTrace
import S8S10.CopyChain

namespace S8S10.PortOrigin.CopyChainTrace

open FanChainTrace (Event Path Routed)

/-- The negative fan's copy is selected by positive auxiliary i. -/
def commEvent (f : Frame) (i : Bool) : Event :=
  ⟨f, ⟨.neg, i.toNat, i.toNat, .neg⟩⟩

/-- The negative fork propagates through the binder and body LAM sockets. -/
def spreadEvent (f : Frame) (side : Polarity) : Event :=
  ⟨f, match side with
      | .pos => ⟨.neg, 0, 2, .pos⟩
      | .neg => ⟨.neg, 1, 3, .neg⟩⟩

def endpoint (p n : Nat) : Polarity → Nat
  | .pos => p
  | .neg => n

theorem comm_routed {f : Frame} (comm : f.action = actionOf .dupPos .dupNeg false)
    (i : Bool) : Routed (commEvent f i) := by
  cases i <;> simp only [Routed,commEvent,comm] <;>
    exact ⟨rfl, by decide, _, rfl, by decide, by decide +revert⟩

theorem spread_routed {f : Frame} (positive : f.action.positive = .lam)
    (negative : f.action.negative = .dupNeg) (side : Polarity) : Routed (spreadEvent f side) := by
  cases side <;> simp only [Routed,spreadEvent,positive,negative] <;>
    cases f.action.pairing.getD false <;>
    exact ⟨rfl, by decide, _, rfl, by decide, by decide +revert⟩

/-- Both branches use the same two located frames. Between them, track the
    copied fork. After the LAM spread, track the chosen outgoing front. -/
theorem of_frames {older between later : List Frame} {comm spread : Frame} {p n : Nat} {i : Bool}
    (prod : CopyChain.Produced comm older spread.negativeId i)
    (kept : ∀ g ∈ between, CopyChain.Kept g spread.negativeId)
    (birth : RepeatedRecognition.atBirth spread p n)
    (safe : ∀ g ∈ later, RepeatedRecognition.survived g p n) (side : Polarity) :
    Path older (later ++ spread :: (between ++ comm :: older)) ⟨comm.negativeId,.neg⟩
      ⟨endpoint p n side,side⟩ [commEvent comm i, spreadEvent spread side] := by
  obtain ⟨action,idEq,_⟩ := prod
  obtain ⟨positive,negative,bindEq,bodyEq⟩ := RepeatedRecognition.atBirth_layout.mp birth
  have first : Path older (comm :: older) ⟨comm.negativeId,.neg⟩ ⟨spread.negativeId,.neg⟩
      [commEvent comm i] := by
    rw [idEq]
    exact Path.fire Path.nil (comm_routed action i)
  have waited := first.waitMany between kept
  have next : Path older (spread :: (between ++ comm :: older)) ⟨comm.negativeId,.neg⟩
      ⟨endpoint p n side,side⟩ [commEvent comm i, spreadEvent spread side] := by
    cases side with
    | pos => rw [endpoint, bindEq]; exact waited.fire (spread_routed positive negative .pos)
    | neg => rw [endpoint, bodyEq]; exact waited.fire (spread_routed positive negative .neg)
  apply next.waitMany
  intro f hf
  obtain ⟨hp,hn,pp,pn,np,nn⟩ := safe f hf
  cases side with
  | pos => exact ⟨hp,pp,pn⟩
  | neg => exact ⟨hn,np,nn⟩

/-- The successful detector yields two nonempty paths with a common producer,
    consumer, and complete waiting intervals, on its own actual history. -/
theorem paths (chain : CopyChain.Chain r p n i) :
    ∃ later spread between comm older,
      r.past = later ++ spread :: (between ++ comm :: older) ∧
      ∀ side, Path older r.past ⟨comm.negativeId,.neg⟩ ⟨endpoint p n side,side⟩
        [commEvent comm i, spreadEvent spread side] := by
  obtain ⟨later,spread,history,past,safe,birth,_,fork⟩ := CopyChain.detect_iff.mp chain
  obtain ⟨between,comm,older,rfl,kept,prod⟩ := CopyChain.forkFrom_iff.mp fork
  refine ⟨later,spread,between,comm,older,past,?_⟩
  rw [past]
  exact of_frames prod kept birth safe

end S8S10.PortOrigin.CopyChainTrace
