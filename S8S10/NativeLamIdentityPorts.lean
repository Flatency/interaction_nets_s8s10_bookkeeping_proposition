import S8S10.NativeLamCopyPorts
import S8S10.FanNativeWires

/-! Exact installed wires needed for the identity-body LAM-copy boundary.
All endpoints refer to an actual native firing, not to a detached test patch. -/
namespace S8S10.PortOrigin.NativeLamIdentityPorts

open NativeLamCopyPorts (lambdaCopy patch)
open FanNativeWires (route)

private theorem active (fire : RefFire o r f u) (act : f.action = lambdaCopy) :
    ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .dupNeg := by
  cases fire with
  | @fire p n pos neg rhs enabled selected =>
    have hp : pos = .lam := congrArg Action.positive act
    have hn : neg = .dupNeg := congrArg Action.negative act
    subst pos; subst neg
    exact enabled

/-- Both consumed labels are recovered from the actual active pair. -/
theorem old_labels (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) :
    Readback.label r.net f.positiveId = some .lam ∧
    Readback.label r.net f.negativeId = some .dupNeg := by
  have regular := FanNativeWires.Regular.of_wellFormed wf
  have cut := active fire act
  exact ⟨ReadbackSockets.label_of_mem regular cut.2.1,
    ReadbackSockets.label_of_mem regular cut.2.2.1⟩

/-- After entering the old negative request, its principal meets the
consumed lambda principal. -/
theorem old_principal_mate (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) :
    Readback.mate r.net (.port f.negativeId 0) = some (.port f.positiveId 0) := by
  apply ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf)
  exact (active fire act).2.2.2.2.2.elim Or.inr Or.inl

/-- Transport any old physical wire whose two endpoints have defined LAM-copy
routes. The native installer itself supplies this routing law. -/
theorem routed_wire (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (wire : r.net.HasWire e d)
    (first : route .lam f.positiveId f.negativeId f.before.nextId e = some x)
    (second : route .lam f.positiveId f.negativeId f.before.nextId d = some y) :
    u.net.HasWire x y := by
  obtain ⟨base,net,_⟩ := NativeLamCopyPorts.after_fire fire act
  rw [base] at first second
  rw [net]
  exact (FanNativeWires.wire_iff (FanNativeWires.Regular.of_wellFormed wf)
    (active fire act) (.inr rfl) (NativeLamCopyPorts.native_patch false) x y).mpr
      (.inl ⟨e,d,wire,first,second⟩)

/-- A direct old identity body becomes the principal wire between the new
negative body front and positive binder front. -/
theorem identity_front_wire (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (identity : r.net.HasWire (.port f.positiveId 2) (.port f.positiveId 1)) :
    u.net.HasWire (.port (f.before.nextId + 3) 0) (.port (f.before.nextId + 2) 0) := by
  apply routed_wire fire act wf identity
  · simp [route]
  · simp [route]

/-- The executable reader sees the same identity-front wire uniquely. -/
theorem identity_front_mate (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (identity : r.net.HasWire (.port f.positiveId 2) (.port f.positiveId 1)) :
    Readback.mate u.net (.port (f.before.nextId + 3) 0) =
      some (.port (f.before.nextId + 2) 0) :=
  ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf))
    (identity_front_wire fire act wf identity)

private theorem route_away (away : e.away p n) :
    route .lam p n base e = some e := by
  cases e with
  | pin => rfl
  | port i s => obtain ⟨hp,hn⟩ := away; simp [route,hp,hn]

/-- An exterior entrance on old request branch b is installed at copied
lambda b's principal port. This also covers a boundary pin entrance. -/
theorem branch_entry_wire (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool)
    (entry : r.net.HasWire e (.port f.negativeId (b.toNat + 1)))
    (away : e.away f.positiveId f.negativeId) :
    u.net.HasWire e (.port (f.before.nextId + b.toNat) 0) := by
  apply routed_wire fire act wf entry (route_away away)
  have ne := (active fire act).1
  cases b <;> simp [route,Ne.symm ne]

/-- The copied lambda selected by the old request branch is the actual
unique next mate of the retained entrance. -/
theorem branch_entry_mate (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool)
    (entry : r.net.HasWire e (.port f.negativeId (b.toNat + 1)))
    (away : e.away f.positiveId f.negativeId) :
    Readback.mate u.net e = some (.port (f.before.nextId + b.toNat) 0) :=
  ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf))
    (branch_entry_wire fire act wf b entry away)

end S8S10.PortOrigin.NativeLamIdentityPorts
