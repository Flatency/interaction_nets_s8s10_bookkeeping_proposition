import S8S10.NativeLamBalancedFrontWitness
import S8S10.NativeAppCopyPorts
import S8S10.NativeResidentReadSurvival

/-! Producer-generated branch wiring in the fixed real balanced-front
fixture. Every wire comes from an actual native patch and explicit survival;
the computed same_branch_mates fixture theorem is not used. -/
namespace S8S10.PortOrigin.NativeLamMarkerProductionWitness

open NativeLamBalancedFrontWitness
open NativeResidentReadSurvival (wire_step)

private theorem pre3 : Schedule.Steps (RefStep oracle) 3 (refInit (fun _ => true) source) s3 :=
  .cons ⟨f0,fire0⟩ (.cons ⟨f1,fire1⟩ (.cons ⟨f2,fire2⟩ .nil))

/-- The first APP-copy produces both wires with the same branch index. -/
theorem first_app_birth (b : Bool) :
    s3.net.HasWire (.port (14+b.toNat) 1) (.port 16 (b.toNat+1)) ∧
    s3.net.HasWire (.port (14+b.toNat) 2) (.port 17 (b.toNat+1)) :=
  NativeAppCopyPorts.installed_wires fire2 rfl b

/-- The actual old request auxiliary supplied by the preceding APP-copy
is installed at lambda branch b; this is the only rerouted external wire. -/
theorem intervening_lambda_entry (b : Bool) :
    s4.net.HasWire (.port (14+b.toNat) 1) (.port (18+b.toNat) 0) := by
  exact NativeLamIdentityPorts.branch_entry_wire fire3 rfl
    (reference_compiled_wellFormed closed pre3) b (first_app_birth b).1
    (by unfold Endpoint.away; cases b <;> decide)

/-- The same lambda branch b owns the new negative body's auxiliary b. -/
theorem intervening_lambda_body (b : Bool) :
    s4.net.HasWire (.port (18+b.toNat) 2) (.port 21 (b.toNat+1)) :=
  (NativeLamCopyPorts.installed_wires fire3 rfl b).2

/-- The final APP-copy again produces its return and argument wires on
one common branch b, independently of any reader or key assumptions. -/
theorem last_app_birth (b : Bool) :
    s5.net.HasWire (.port (22+b.toNat) 1) (.port 24 (b.toNat+1)) ∧
    s5.net.HasWire (.port (22+b.toNat) 2) (.port 25 (b.toNat+1)) :=
  NativeAppCopyPorts.installed_wires fire4 rfl b

/-- The generated wires survive because their endpoints avoid each later
pair's consumed node IDs. No terminal stack condition appears here. -/
theorem produced_wires (b : Bool) :
    s5.net.HasWire (.port 17 (b.toNat+1)) (.port (14+b.toNat) 2) ∧
    s5.net.HasWire (.port (14+b.toNat) 1) (.port (18+b.toNat) 0) ∧
    s5.net.HasWire (.port (18+b.toNat) 2) (.port 21 (b.toNat+1)) ∧
    s5.net.HasWire (.port 25 (b.toNat+1)) (.port (22+b.toNat) 2) ∧
    s5.net.HasWire (.port (22+b.toNat) 1) (.port 24 (b.toNat+1)) := by
  have first : s3.net.HasWire (.port 17 (b.toNat+1)) (.port (14+b.toNat) 2) :=
    (first_app_birth b).2.elim Or.inr Or.inl
  have first4 : s4.net.HasWire (.port 17 (b.toNat+1)) (.port (14+b.toNat) 2) :=
    wire_step fire3 first
      (by unfold Endpoint.away; cases b <;> decide)
      (by unfold Endpoint.away; cases b <;> decide)
  have first5 : s5.net.HasWire (.port 17 (b.toNat+1)) (.port (14+b.toNat) 2) :=
    wire_step fire4 first4
      (by unfold Endpoint.away; cases b <;> decide)
      (by unfold Endpoint.away; cases b <;> decide)
  have entry5 : s5.net.HasWire (.port (14+b.toNat) 1) (.port (18+b.toNat) 0) :=
    wire_step fire4 (intervening_lambda_entry b)
      (by unfold Endpoint.away; cases b <;> decide)
      (by unfold Endpoint.away; cases b <;> decide)
  have body5 : s5.net.HasWire (.port (18+b.toNat) 2) (.port 21 (b.toNat+1)) :=
    wire_step fire4 (intervening_lambda_body b)
      (by unfold Endpoint.away; cases b <;> decide)
      (by unfold Endpoint.away; cases b <;> decide)
  exact ⟨first5,entry5,body5,(last_app_birth b).2.elim Or.inr Or.inl,(last_app_birth b).1⟩

/-- The actual executable mates follow from those generated/surviving wires
and well-formedness of the real compiled prefix. They are not computed anew. -/
theorem produced_mates (b : Bool) :
    Readback.mate s5.net (.port 17 (b.toNat+1)) = some (.port (14+b.toNat) 2) ∧
    Readback.mate s5.net (.port (14+b.toNat) 1) = some (.port (18+b.toNat) 0) ∧
    Readback.mate s5.net (.port (18+b.toNat) 2) = some (.port 21 (b.toNat+1)) ∧
    Readback.mate s5.net (.port 25 (b.toNat+1)) = some (.port (22+b.toNat) 2) ∧
    Readback.mate s5.net (.port (22+b.toNat) 1) = some (.port 24 (b.toNat+1)) := by
  have regular := FanNativeWires.Regular.of_wellFormed (reference_compiled_wellFormed closed pre5)
  obtain ⟨first,entry,body,last,arg⟩ := produced_wires b
  exact ⟨ReadbackSockets.mate_of_wire regular first,
    ReadbackSockets.mate_of_wire regular entry,
    ReadbackSockets.mate_of_wire regular body,
    ReadbackSockets.mate_of_wire regular last,
    ReadbackSockets.mate_of_wire regular arg⟩

end S8S10.PortOrigin.NativeLamMarkerProductionWitness
