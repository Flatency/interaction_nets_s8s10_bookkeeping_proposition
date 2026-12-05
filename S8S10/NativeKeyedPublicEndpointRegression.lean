import S8S10.NativeKeyedPublicEndpoint
import S8S10.NativeLamDynamicWitness

/-! A compiled trace whose original root observation becomes available
only after the final NFRC cancellation. No fan report is involved, so
the exact frames are admitted by every public reader. -/
namespace S8S10.PortOrigin.NativeKeyedPublicEndpoint.Regression

open SourceTableSemantics (Reader Fires)
open Schedule (Trace Steps)

def identity : Term := .lam (.var 0)
def source : Term := .app identity identity
private def constantOracle : Oracle := fun _ _ _ => true
private def advance (r : RefState) (i j : Nat) (a b : Tag) : RefState :=
  ⟨contract nativeSignature r.net i j a b ((nativeRhs true a b).getD default),
    frameOf constantOracle r i j a b :: r.past⟩
def s0 := refInit (fun _ => true) source
def f0 := frameOf constantOracle s0 2 1 .lam .app
def s1 := advance s0 2 1 .lam .app
def f1 := frameOf constantOracle s1 3 0 .lam .nfrcNeg
def s2 := advance s1 3 0 .lam .nfrcNeg
def f2 := frameOf constantOracle s2 5 6 .nfrcPos .nfrcNeg
def s3 := advance s2 5 6 .nfrcPos .nfrcNeg

private theorem edge0 : RefFire constantOracle s0 f0 s1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem edge1 : RefFire constantOracle s1 f1 s2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem edge2 : RefFire constantOracle s2 f2 s3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

private theorem nonfan (hit : RefFire o r f s) (off : f.action.pairing = none) :
    Fires R t r f s :=
  SourceTableSemantics.of_justified hit (by intro b paired; rw [off] at paired; cases paired)

def published (R : Reader) : Trace (Fires R source) [f0,f1,f2] s0 s3 :=
  .cons (nonfan edge0 rfl) (.cons (nonfan edge1 rfl) (.cons (nonfan edge2 rfl) .nil))

private theorem r0 : Ready s0 f0 := by
  constructor
  · intro _ no
    exact (no (by unfold Net.HasWire; decide +kernel)).elim
  · intro wrong
    cases wrong
  · intro wrong
    cases wrong
private theorem r1 : Ready s1 f1 := by
  constructor <;> intro wrong <;> cases wrong
private theorem r2 : Ready s2 f2 := by
  constructor <;> intro wrong <;> cases wrong

theorem all_ready (R : Reader) : Checks (published R) :=
  .cons (edge := nonfan edge0 rfl) r0
    (.cons (edge := nonfan edge1 rfl) r1 (.cons (edge := nonfan edge2 rfl) r2 .nil))

theorem ordinary_endpoint : ReadsRoot s3.net identity := ⟨2,by decide +kernel⟩

/-- Intermediate ordinary root reading does not enter the unary wrapper. -/
theorem ordinary_initial_missing (fuel : Nat) :
    Readback.readAt s0.net fuel [] (.pin 0) = none := by cases fuel <;> rfl

theorem verified_endpoint (R : Reader) : Quot.mk Term.Beta source = Quot.mk Term.Beta identity :=
  compiled_conversion (by simp [source,identity,Term.Closed,Term.Scoped])
    (published R) (all_ready R) ordinary_endpoint


namespace RepeatedOwner

open NativeLamChainWitness (fire0 fire1 closed)
open NativeLamRequestRevisitWitness (fire2 value boundary_read)
open NativeLamFrontCopyWitness (s4 f3 fire3)
open NativeCommReachableRoot (Reads)

private abbrev src := NativeLamChainWitness.source
private abbrev prior := NativeLamRequestRevisitWitness.s3

theorem prefix_public (R : Reader) :
    Trace (Fires R src)
      [NativeLamChainWitness.f0,NativeLamChainWitness.f1,NativeLamRequestRevisitWitness.f2]
      NativeLamChainWitness.s0 prior :=
  .cons (nonfan fire0 rfl) (.cons (nonfan fire1 rfl) (.cons (nonfan fire2 rfl) .nil))

theorem last_public (R : Reader) : Fires R src prior f3 s4 :=
  nonfan fire3 rfl

private theorem last_ready : Ready prior f3 := by
  constructor
  · intro wrong
    cases wrong
  · intro _ v observed
    obtain ⟨_,before⟩ := observed
    have known := boundary_read (fun _ => [])
    have eq := NativeKeyedOrdinaryRead.decode_unique before known
    subst v
    exact ⟨9,known,NativeLamDynamicWitness.deltaK_checked _⟩
  · intro wrong
    cases wrong

/-- The same integrated public dispatcher handles an actual nested
front-copy after an arbitrary-reader public prefix. Its readiness comes
from the corresponding successful old finite root certificate. -/
theorem copied (R : Reader) : ∃ count out,
    Steps Term.Beta count value out ∧ Reads s4 (fun _ => []) out :=
  step closed (prefix_public R) (last_public R) last_ready ⟨9,boundary_read _⟩

end RepeatedOwner

end S8S10.PortOrigin.NativeKeyedPublicEndpoint.Regression
