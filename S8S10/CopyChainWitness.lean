import S8S10.VerifiedReplay
import S8S10.RepeatedInterleavings
import S8S10.CopyChain

namespace S8S10.PortOrigin.HistoryOracle.CopyChainWitness

open VerifiedReplay (AtAddress)

/-- Rotate and beta-contract both calls, leaving the two I spreads pending. -/
def commonScript : List VerifiedReplay.Address :=
  RepeatedInterleavings.script ⟨false, false⟩ [false, false, true, true]

private def commonWalk := VerifiedReplay.walk RepeatedTrace.initial commonScript

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem common_ok : commonWalk.toOption.isSome = true := by decide +kernel

def ready : RefState := (commonWalk.toOption.get common_ok).val

theorem prefix_trace : Schedule.Trace AtAddress commonScript RepeatedTrace.initial ready :=
  (commonWalk.toOption.get common_ok).property

theorem reachable : Schedule.Steps VerifiedStep 21 RepeatedTrace.initial ready :=
  VerifiedReplay.trace_steps prefix_trace

def spread (i : Bool) : VerifiedReplay.Address := (30 + i.toNat, 38 + i.toNat)

private def firstStep (first : Bool) := VerifiedReplay.step ready (spread first)

private theorem first_ok (first : Bool) : (firstStep first).toOption.isSome = true := by
  cases first <;> decide +kernel

def mid (first : Bool) : RefState := ((firstStep first).toOption.get (first_ok first)).val

private def secondStep (first : Bool) := VerifiedReplay.step (mid first) (spread !first)

private theorem second_ok (first : Bool) : (secondStep first).toOption.isSome = true := by
  cases first <;> decide +kernel

def terminal (first : Bool) : RefState := ((secondStep first).toOption.get (second_ok first)).val

def pos (first i : Bool) : Nat := if first == i then 59 else 63
def neg (first i : Bool) : Nat := if first == i then 60 else 64

private instance (g : Net Tag) (p n : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g p n a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

/-- Both LAM × DUP− redexes are already active in one pre-state. Either
    one-step successor still has the sibling's original redex at the same
    address, and the strict checker fires that redex next. -/
theorem swap (first : Bool) :
    Schedule.Steps VerifiedStep 21 RepeatedTrace.initial ready ∧
    (∀ i : Bool, ActiveAt nativeSignature ready.net (spread i).1 (spread i).2 .lam .dupNeg) ∧
    AtAddress ready (spread first) (mid first) ∧
    ActiveAt nativeSignature (mid first).net (spread !first).1 (spread !first).2 .lam .dupNeg ∧
    AtAddress (mid first) (spread !first) (terminal first) := by
  exact ⟨reachable, by decide +kernel, ((firstStep first).toOption.get (first_ok first)).property,
    by cases first <;> decide +kernel, ((secondStep first).toOption.get (second_ok first)).property⟩

theorem endpoint_reachable (first : Bool) :
    Schedule.Steps VerifiedStep 23 RepeatedTrace.initial (terminal first) := by
  obtain ⟨pre, _, ⟨f, fire, _⟩, _, ⟨g, next, _⟩⟩ := swap first
  exact (pre.snoc ⟨f, fire⟩).snoc ⟨g, next⟩

theorem fronts_active (first i : Bool) :
    ActiveAt nativeSignature (terminal first).net (pos first i) (neg first i) .dupPos .dupNeg := by
  cases first <;> cases i <;> decide +kernel

/-- In both orders, follow each live pair through the I spread and back
    through every intervening interaction to copy slot i of the binder COMM. -/
theorem chain (first i : Bool) :
    CopyChain.Chain (terminal first) (pos first i) (neg first i) i := by
  cases first <;> cases i <;> decide +kernel

/-- The common tenth frame is the binder COMM. Its allocation base is 38,
    so each later spread consumes the physical fork at its own copy slot. -/
theorem binder_frame (first : Bool) :
    (((terminal first).past.reverse[9]?).map (fun f =>
      (f.positiveId, f.negativeId, f.action, f.before.nextId))) =
      some (28, 15, actionOf .dupPos .dupNeg false, 38) := by
  cases first <;> decide +kernel

/-- The different allocator addresses give the same local lexical binding
    on every branch pairing, also for independently chosen source histories. -/
theorem swapped_wires (seen : RepeatedHistoryMeeting.Seen moves i part)
    (seen' : RepeatedHistoryMeeting.Seen moves' i part') (j l : Bool) :
    RepeatedHistoryMeeting.probe part (terminal false) (pos false i) (neg false i) j l =
      RepeatedHistoryMeeting.probe part' (terminal true) (pos true i) (neg true i) j l :=
  CopyChain.same_wires (replay_verified (endpoint_reachable false) (fun _ _ _ => false))
    (replay_verified (endpoint_reachable true) (fun _ _ _ => false))
    (chain false i) (chain true i) seen seen' j l

end S8S10.PortOrigin.HistoryOracle.CopyChainWitness
