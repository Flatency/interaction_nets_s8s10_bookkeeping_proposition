import S8S10.LampingReferenceTracesCore
import S8S10.LampingReadingSpecCore
import S8S10.SourceTableSemanticsCore

namespace S8S10.PortOrigin.FiniteNativeReplay

open Schedule (Trace)
open LampingReferenceTraces (AnyFire)

/-- One witness for one finite schedule. Before the specified starting
    depth and beyond the recorded interval its answers carry no meaning. -/
def recorded (base : Nat) (fs : List Frame) : Oracle := fun r _ _ =>
  (fs[r.past.length - base]?.bind (fun f => f.action.pairing)).getD false

/-- Every edge is reproduced with its literal frame and successor, including
    the native IDs, pre-net, existing history and newly allocated cells. -/
theorem raw (pre : Trace AnyFire fs r s) :
    Trace (RefFire (recorded r.past.length fs)) fs r s := by
  suffices aux : ∀ {u v rest}, Trace AnyFire rest u v → r.past.length ≤ u.past.length →
      fs.drop (u.past.length-r.past.length) = rest → Trace (RefFire (recorded r.past.length fs)) rest u v from
    aux pre (Nat.le_refl _) (by simp)
  intro u v rest path
  induction path with
  | nil => exact fun _ _ => .nil
  | @cons u f w rest z edge _ ih =>
    intro le remaining
    obtain ⟨o,native⟩ := edge
    have head : fs[u.past.length-r.past.length]? = some f := by
      simpa [List.head?_drop] using congrArg List.head? remaining
    have step := LampingReadingSpec.switch_at (other := recorded r.past.length fs) native
      (fun bit hit => by simp [recorded,head,hit])
    have len : w.past.length = u.past.length+1 := by cases native; rfl
    apply Trace.cons step (ih (by omega) ?_)
    rw [show w.past.length-r.past.length = (u.past.length-r.past.length)+1 by omega]
    simpa [List.tail_drop] using congrArg List.tail remaining

theorem raw_iff : Trace AnyFire fs r s ↔ ∃ o, Trace (RefFire o) fs r s :=
  ⟨fun pre => ⟨_,raw pre⟩,fun ⟨_,pre⟩ => LampingReferenceTraces.forget pre⟩

theorem forgetReader (pre : Trace (SourceTableSemantics.Fires R t) fs r s) : Trace AnyFire fs r s := by
  induction pre with
  | nil => exact .nil
  | cons edge _ ih => obtain ⟨bit,h⟩ := edge.1; exact .cons ⟨_,h⟩ ih

/-- This oracle is a witness for the supplied prefix only. No source
    correctness of its answers on any other schedule follows. -/
theorem fixed (pre : Trace (SourceTableSemantics.Fires R t) fs r s) : ∃ o, Trace (RefFire o) fs r s :=
  raw_iff.mp (forgetReader pre)

end S8S10.PortOrigin.FiniteNativeReplay
