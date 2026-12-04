import S8S10.NativeKeyedReadCore

/-! Actual native socket/view adapter, shared by component and local readers. -/
namespace S8S10.PortOrigin.NativeOrdinaryComponentRead

/-- The native demand-transparent observer uses precisely the same native sockets. -/
theorem native_view (g : Net Tag) (e : Endpoint) :
    DemandTransparentRead.view g e = match Readback.mate g e with
      | some (.port n s) => classify (Readback.label g n) n s | _ => .stuck := by
  unfold DemandTransparentRead.view Readback.view
  cases mate : Readback.mate g e with
  | none => rfl
  | some ep => cases ep with
    | pin => rfl
    | port n s =>
      cases h : Readback.label g n with
      | none => cases s with
        | zero => simp only [h] <;> rfl
        | succ s => cases s <;> simp only [h] <;> rfl
      | some tag =>
        cases s with
        | zero => cases tag <;> simp only [h] <;> rfl
        | succ s => cases s with
          | zero => cases tag <;> simp only [h] <;> rfl
          | succ s => cases s <;> cases tag <;> simp only [h] <;> rfl


end S8S10.PortOrigin.NativeOrdinaryComponentRead
