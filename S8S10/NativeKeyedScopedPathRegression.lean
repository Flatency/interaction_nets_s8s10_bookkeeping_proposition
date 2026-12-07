import S8S10.NativeKeyedScopedBeta

/-! A well-formed local witness for alternate itineraries. Keys and
initial stack are supplied by the test, not obtained from compiled
provenance. The actual non-direct beta installation is used. -/
namespace S8S10.PortOrigin.NativeKeyedScopedPathRegression

open NativeBalancedFanRead (rawMove rawRead)
open NativeKeyedBetaBody (Compatible ScopedOperand SupportedBy isCut)

private def g : Net Tag := ⟨
  [(0,.lam),(1,.app),(2,.dupPos),(3,.lam),(4,.lam),(5,.dupNeg),(6,.eraNeg)],
  [(.pin 0,.port 1 2),(.port 0 0,.port 1 0),(.port 1 1,.port 2 0),
   (.port 2 1,.port 3 0),(.port 2 2,.port 4 0),(.port 3 1,.port 3 2),
   (.port 4 1,.port 4 2),(.port 0 2,.port 5 1),(.port 5 0,.port 0 1),
   (.port 5 2,.port 6 0)]⟩
private def key (_ : Nat) (_ : Tag) : Unit := ()
private def old : FanContext.Context Unit := fun _ => [true]
private def arriving : FanContext.Context Unit := FanContext.push () false old
private def identity : Term := .lam (.var 0)

private theorem wf : g.WellFormed nativeSignature [.neg] := by decide +kernel
private theorem live : ActiveAt nativeSignature g 0 1 .lam .app := by
  unfold ActiveAt Net.HasWire
  decide +kernel

/-- Both retained copies read the same term, but at different physical
lambda ports. The original exact-itinerary certificate rejects this cut. -/
theorem old_alternative :
    rawRead g key 3 [] old (.port 1 1) = some identity ∧
    ScopedOperand g key 0 1 [] identity [] arriving ∧
    ¬ Compatible (rawMove g key) 3 old arriving (.port 1 1) := by
  refine ⟨by decide +kernel,⟨3,by decide +kernel,by decide +kernel⟩,?_⟩
  intro compat
  have head := compat.1
  change Readback.View.follow (.port 2 2) = .follow (.port 2 1) at head
  cases head

/-- The new selected-cut proof derives the actual beta result despite
the two operand itineraries choosing different retained copies. -/
theorem local_installed :
    ∃ fuel, rawRead (IdentityBetaContext.after g 0 1) key fuel [] old (.pin 0) = some identity := by
  have body : rawRead g key 2 [0] old (.port 0 2) = some (.var 0) := by decide +kernel
  have operand := old_alternative.1
  have support : SupportedBy g key 0 1 [] (ScopedOperand g key 0 1 [] identity) 2 [] old (.port 0 2) := by
    change (true = true) ∧ (.port 5 0 : Endpoint).away 0 1 ∧
      (.port 5 0 : Endpoint).away 0 1 ∧ ScopedOperand g key 0 1 [] identity [] arriving
    exact ⟨rfl,by decide,by decide,old_alternative.2.1⟩
  have notCut : isCut g key 0 [] [] old (.port 0 2) = false := rfl
  have link := NativeKeyedBetaBody.body_link (key := key) (ctx := old) (e' := .pin 0)
    wf live rfl notCut (by unfold Net.HasWire; decide +kernel) trivial
  obtain ⟨fuel,read⟩ := NativeKeyedBetaBody.read_substitute_scoped wf live
    (nextKey := key) (by intros; rfl) support body link
  exact ⟨fuel,read⟩

end S8S10.PortOrigin.NativeKeyedScopedPathRegression
