import S8S10.NativeKeyedCursorInverse
import S8S10.NativeKeyedBetaFrontier

namespace S8S10.PortOrigin.NativeKeyedFrontierUniqueness
open NativeKeyedCursorInverse (Layer Route)
open NativeKeyedBetaFrontier (SelectedAt)
variable [DecidableEq K] {key : Nat → Tag → K}

private theorem extend_route
    (path : SelectedAt g key j fuel st e p out q)
    (pre : Route g key root (e,st) depth head oldFrames) :
    ∃ n fs, Route g key root (q,out) n (head ++ p) fs := by
  induction path generalizing depth head oldFrames with
  | here hit => exact ⟨_,_,by simpa using pre⟩
  | body skip move child ih =>
    obtain ⟨n,fs,trace⟩ := ih (Route.extend pre (Layer.of_move move .body))
    exact ⟨n,fs,by simpa [List.append_assoc] using trace⟩
  | fn skip move child ih =>
    obtain ⟨n,fs,trace⟩ := ih (Route.extend pre (Layer.of_move move .fn))
    exact ⟨n,fs,by simpa [List.append_assoc] using trace⟩
  | arg skip move child ih =>
    obtain ⟨n,fs,trace⟩ := ih (Route.extend pre (Layer.of_move move .arg))
    exact ⟨n,fs,by simpa [List.append_assoc] using trace⟩
  | follow skip move child ih =>
    obtain ⟨n,fs,trace⟩ := ih (Route.extend pre (Layer.of_move move .follow))
    exact ⟨n,fs,by simpa using trace⟩

theorem SelectedAt.route (path : SelectedAt g key j fuel st e p out q) :
    ∃ n fs, Route g key (e,st) (q,out) n p fs := by
  obtain ⟨n,fs,trace⟩ := extend_route path Route.start
  exact ⟨n,fs,by simpa using trace⟩

/-- The two selected visits enter through the same physical wire
(APP.result). If their syntax addresses differ, their full contexts
must distinguish them, even with different reader fuel. -/
theorem selected_context_ne (reg : FanNativeWires.Regular g)
    (left : SelectedAt g key j fuel st (.pin pin) p out₁ q₁)
    (right : SelectedAt g key j more st (.pin pin) q out₂ q₂)
    (different : p ≠ q) : out₁ ≠ out₂ := by
  intro same
  have wire1 := (PassiveReadNormal.mate_wire left.mate).symm
  have wire2 := (PassiveReadNormal.mate_wire right.mate).symm
  have endpoints := Option.some.inj
    ((ReadbackSockets.mate_of_wire reg wire1).symm.trans (ReadbackSockets.mate_of_wire reg wire2))
  cases same
  cases endpoints
  obtain ⟨_,_,one⟩ := SelectedAt.route left
  obtain ⟨_,_,two⟩ := SelectedAt.route right
  exact different (one.unique reg two).2.1

/-- At least one real keyed stack distinguishes two addresses that
both select the same physical APP. This does not bound stack depth or
identify a particular witness key in arbitrary graphs. -/
theorem selected_stack_ne (reg : FanNativeWires.Regular g)
    (left : SelectedAt g key j fuel st (.pin pin) p out₁ q₁)
    (right : SelectedAt g key j more st (.pin pin) q out₂ q₂)
    (different : p ≠ q) : ∃ k, out₁ k ≠ out₂ k := by
  apply Classical.byContradiction
  intro no
  exact selected_context_ne reg left right different
    (funext fun k => Classical.byContradiction fun ne => no ⟨k,ne⟩)

/-- Different visits to the same selected APP expose an actual branch
of a negative fan when their two actual read paths are followed back. -/
theorem selected_reverse_fork (reg : FanNativeWires.Regular g)
    (left : SelectedAt g key j fuel st (.pin pin) p out₁ q₁)
    (right : SelectedAt g key j more st (.pin pin) q out₂ q₂)
    (different : p ≠ q) :
    NativeKeyedCursorInverse.ReverseFork g key (q₁,out₁) (q₂,out₂) := by
  have wire1 := (PassiveReadNormal.mate_wire left.mate).symm
  have wire2 := (PassiveReadNormal.mate_wire right.mate).symm
  have endpoints := Option.some.inj
    ((ReadbackSockets.mate_of_wire reg wire1).symm.trans (ReadbackSockets.mate_of_wire reg wire2))
  obtain ⟨_,_,one⟩ := SelectedAt.route left
  obtain ⟨_,_,two⟩ := SelectedAt.route right
  exact one.reverse_fork reg two endpoints (selected_context_ne reg left right different)

end S8S10.PortOrigin.NativeKeyedFrontierUniqueness
