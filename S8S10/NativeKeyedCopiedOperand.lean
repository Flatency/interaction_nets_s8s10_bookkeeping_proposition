import S8S10.FanNativeWires
import S8S10.NativeKeyedFanControl
import S8S10.NativeAnnLayerAdapter
import S8S10.NativeKeyedBetaBody

/-! A local history obstruction to empty-stack operand support. This is not
lambda-copy readback preservation: the endpoint can be an operand of a
*different*, retained beta redex inside the shared copied body. -/
namespace S8S10.PortOrigin.NativeKeyedCopiedOperand
open NativeBalancedFanRead (rawMove rawRead action positions)
open FanNativeWires (Regular route)

def patch : Net Tag := (nativeRhs false .lam .dupNeg).getD default
theorem native_patch (choice : Bool) : nativeRhs choice .lam .dupNeg = some patch := by
  cases choice <;> rfl
def output (g : Net Tag) (p n : Nat) := contract nativeSignature g p n .lam .dupNeg patch

private theorem front_node (g : Net Tag) (p n : Nat) :
    (g.nextId+2,Tag.dupPos) ∈ (output g p n).nodes := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(2,Tag.dupPos),by decide,rfl⟩

private theorem copy_node (g : Net Tag) (p n : Nat) (b : Bool) :
    (g.nextId+b.toNat,Tag.lam) ∈ (output g p n).nodes := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(b.toNat,Tag.lam),by cases b <;> decide,rfl⟩

private theorem layer [DecidableEq K] (key : Nat → Tag → K)
    (reg : Regular g) (w : g.HasWire e (.port i s)) (node : (i,t) ∈ g.nodes) :
    rawMove g key e ctx = action (some (t,key i t)) i s ctx := by
  simp only [rawMove,ReadbackSockets.mate_of_wire reg w,
    ReadbackSockets.label_of_mem reg node,Option.map_some]

/-- Actual installation sends every old use of the copied binder to the
new positive front. Its pop then selects exactly the new binder owner.
No key equation, target read, or global lambda-copy simulation is assumed. -/
theorem layers [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (use : g.HasWire e (.port p 1))
    (entry : route .lam p n g.nextId e = some z) (ctx : FanContext.Context K) :
    rawMove (output g p n) key z ctx =
      action (some (.dupPos,key (g.nextId+2) .dupPos)) (g.nextId+2) 0 ctx ∧
    ∀ (b : Bool) (next : FanContext.Context K),
      rawMove (output g p n) key (.port (g.nextId+2) (if b then 2 else 1)) next =
        (.binder (g.nextId+b.toNat),next) := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (native_patch false)))
  have moved : (output g p n).HasWire z (.port (g.nextId+2) 0) :=
    (FanNativeWires.wire_iff reg live (.inr rfl) (native_patch false) _ _).mpr
      (.inl ⟨e,.port p 1,use,entry,by simp [route]⟩)
  refine ⟨layer key after moved (front_node g p n),?_⟩
  intro b next
  have grid : (output g p n).HasWire
      (.port (g.nextId+2) (if b then 2 else 1)) (.port (g.nextId+b.toNat) 1) :=
    (FanNativeWires.wire_iff reg live (.inr rfl) (native_patch false) _ _).mpr
      (.inr ⟨b.toNat,0,by cases b <;> decide,by decide,.inr ⟨rfl,by cases b <;> rfl⟩⟩)
  exact layer key after grid (copy_node g p n b) (ctx := next)

/-- Exact two-layer read, allowing repeated owner IDs in env. The top bit
is necessary; tail bits and all other keys are unobserved at this operand. -/
theorem read_copied_use [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (use : g.HasWire e (.port p 1))
    (entry : route .lam p n g.nextId e = some z)
    (fuel : Nat) (env : List Nat) (ctx : FanContext.Context K) :
    rawRead (output g p n) key (fuel+2) env ctx z =
      match ctx (key (g.nextId+2) .dupPos) with
      | [] => none
      | b :: _ => match positions env (g.nextId+b.toNat) with
        | [idx] => some (.var idx)
        | _ => none := by
  obtain ⟨first,second⟩ := layers (key := key) wf live use entry ctx
  cases stack : ctx (key (g.nextId+2) .dupPos) with
  | nil => simp only [rawRead,NativeBalancedFanRead.decode.eq_2,first,action,stack]
  | cons b tail =>
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,first,action,stack,second]
    rfl

/-- No lexical environment or additional fuel can repair an empty producer
stack at a retained use of a binder just copied by the actual rule. -/
theorem empty_impossible [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (use : g.HasWire e (.port p 1))
    (entry : route .lam p n g.nextId e = some z)
    (fuel : Nat) (env : List Nat) :
    rawRead (output g p n) key fuel env (fun _ => []) z = none := by
  cases fuel with
  | zero => rfl
  | succ k =>
    have first := (layers (key := key) wf live use entry (fun _ => [])).1
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,first,action]

/-- The obstruction holds after any real closed-source prefix, at every
retained operand directly using the lambda about to be copied. The only
local geometry premise is the old binder-use wire; output keys are actual. -/
theorem compiled_empty_impossible (closed : source.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A source) r)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (use : r.net.HasWire e (.port f.positiveId 1))
    (away : e.away f.positiveId f.negativeId) (fuel : Nat) (env : List Nat) :
    rawRead s.net (NativeRetainedFanNames.labelKey s) fuel env (fun _ => []) e = none := by
  have wf := reference_compiled_wellFormed closed pre
  cases step with
  | @fire p n a b rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    rw [native_patch] at selected
    cases selected
    apply empty_impossible wf live use _ fuel env
    cases e with
    | pin => rfl
    | port v slot =>
      change v ≠ p ∧ v ≠ n at away
      simp [route,away.1,away.2]

/-- A different producer's push cannot affect this operand's two-layer
old read. This discharges stack compatibility from the installed geometry
and key inequality, even though empty-stack readability is impossible. -/
theorem compatible_push_other [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (use : g.HasWire e (.port p 1))
    (entry : route .lam p n g.nextId e = some z)
    (different : other ≠ key (g.nextId+2) .dupPos)
    (fuel : Nat) (ctx : FanContext.Context K) (b : Bool) :
    NativeKeyedBetaBody.Compatible (rawMove (output g p n) key) fuel
      ctx (FanContext.push other b ctx) z := by
  obtain ⟨first,second⟩ := layers (key := key) wf live use entry ctx
  have first' := (layers (key := key) wf live use entry (FanContext.push other b ctx)).1
  have same : (FanContext.push other b ctx) (key (g.nextId+2) .dupPos) =
      ctx (key (g.nextId+2) .dupPos) := by simp [FanContext.push,Ne.symm different]
  cases fuel with
  | zero => trivial
  | succ fuel =>
    cases stack : ctx (key (g.nextId+2) .dupPos) with
    | nil => simp [NativeKeyedBetaBody.Compatible,first,first',action,same,stack]
    | cons bit tail =>
      simp only [NativeKeyedBetaBody.Compatible,first,first',action,same,stack]
      refine ⟨trivial,?_⟩
      cases fuel with
      | zero => trivial
      | succ fuel => simp [NativeKeyedBetaBody.Compatible,second]

end S8S10.PortOrigin.NativeKeyedCopiedOperand
