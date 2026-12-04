import S8S10.MixedOpenPorts

namespace S8S10.PortOrigin.MixedOpenPorts

def Hit.rename (f : Nat → Nat) (h : Hit) : Hit :=
  ⟨match h.head with
   | .lam n => .lam (f n)
   | .app => .app
   | .var n => .var (f n)
   | .boundary e => .boundary (renameEndpoint f e), h.env.map f⟩

/-- The cut-open observation only uses incidence, node tags and source
    syntax. Both alternatives of every remaining positive fan are carried
    across the same map, including their enclosing lambda environments. -/
theorem survey_transport {g h : Net Tag} {f : Nat → Nat}
    (wire : ∀ e, Readback.mate h (renameEndpoint f e) = (Readback.mate g e).map (renameEndpoint f))
    (tag : ∀ i, Readback.label h (f i) = Readback.label g i)
    (fuel : Nat) (path : Source.Addr) (env : List Nat) (sink : Endpoint) :
    survey h fuel path (env.map f) (renameEndpoint f sink) =
      (survey g fuel path env sink).map (List.map (Hit.rename f)) := by
  induction fuel generalizing path env sink with
  | zero => rfl
  | succ fuel ih =>
    simp only [survey,Readback.view_transport wire tag]
    cases v : Readback.view g sink with
    | binder n => cases path <;> rfl
    | abstraction n =>
      cases path with
      | nil => rfl
      | cons b rest => cases b <;> first | exact ih rest (n::env) (.port n 2) | rfl
    | application l r =>
      cases path with
      | nil => rfl
      | cons b rest => cases b <;> simp [Readback.View.rename,ih]
    | follow next => exact ih path env next
    | stuck =>
      simp only [Readback.View.rename,wire]
      cases e : Readback.mate g sink with
      | none => cases path <;> rfl
      | some endp =>
        cases endp with
        | pin => cases path <;> rfl
        | port n k =>
          cases k with
          | succ => cases path <;> rfl
          | zero =>
            simp only [Option.map_some,renameEndpoint,tag]
            split
            · rw [show Endpoint.port (f n) 1 = renameEndpoint f (.port n 1) from rfl,
                  show Endpoint.port (f n) 2 = renameEndpoint f (.port n 2) from rfl,
                  ih,ih]
              cases survey g fuel path env (.port n 1) <;> cases survey g fuel path env (.port n 2) <;>
                simp
            · cases path <;> rfl

theorem acrossDemand_transport {g h : Net Tag} {f : Nat → Nat}
    (wire : ∀ e, Readback.mate h (renameEndpoint f e) = (Readback.mate g e).map (renameEndpoint f))
    (tag : ∀ i, Readback.label h (f i) = Readback.label g i) (kind : Tag) (e : Endpoint) :
    acrossDemand h kind (renameEndpoint f e) = (acrossDemand g kind e).map (renameEndpoint f) := by
  simp only [acrossDemand,wire]
  cases Readback.mate g e with
  | none => rfl
  | some ep =>
    cases ep with
    | pin => rfl
    | port n k =>
      cases k with
      | zero => rfl
      | succ k => cases k with
        | succ => rfl
        | zero =>
          simp only [Option.map_some,renameEndpoint,tag]
          cases Readback.label g n == some kind <;> simp [guard,failure,Option.bind]
          exact wire (.port n 0)

/-- The same four socket observations in any presentation of this open
    context that preserves incident wires, port numbers and tags. -/
theorem transported_sockets {g : Net Tag} {f : Nat → Nat}
    (wire : ∀ e, Readback.mate g (renameEndpoint f e) = (Readback.mate context e).map (renameEndpoint f))
    (tag : ∀ i, Readback.label g (f i) = Readback.label context i) (row col : Bool) :
    survey g 24 (MixedLateBinding.binderPath row) [] (.pin 0) = some
      [⟨.lam (f (binderId row)),[f 18]⟩,⟨.boundary (renameEndpoint f (boundarySink row)),[f 18]⟩] ∧
    survey g 24 (MixedLateBinding.varPath row col) [] (.pin 0) = some
      [⟨.lam (f (binderId col)),[f (binderId row),f 18]⟩,
       ⟨.boundary (renameEndpoint f (boundarySink col)),[f (binderId row),f 18]⟩] ∧
    acrossDemand g .nfrcPos (.port (f (binderId row)) 1) = some (Socket.positive row).endpoint ∧
    acrossDemand g .nfrcNeg (renameEndpoint f (boundarySink col)) = some (Socket.negative col).endpoint := by
  have observe (path : Source.Addr) : survey g 24 path [] (.pin 0) =
      (atPath path).map (List.map (Hit.rename f)) :=
    survey_transport wire tag 24 path [] (.pin 0)
  refine ⟨by rw [observe,binder_candidates]; rfl,by rw [observe,variable_candidates]; rfl,?_,?_⟩
  · have h := acrossDemand_transport wire tag .nfrcPos (.port (binderId row) 1)
    rw [binder_socket] at h
    cases row <;> exact h
  · rw [acrossDemand_transport wire tag,variable_socket]
    cases col <;> rfl

end S8S10.PortOrigin.MixedOpenPorts
