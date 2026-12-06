import S8S10.RepeatedBirthPublicComm
import S8S10.NativeFanPublicTrace

namespace S8S10.PortOrigin.RepeatedBirthPublicRoot
open RepeatedBirthPublicComm (reader frame after closed)
open RepeatedTrace (canonical)
open NativeRetainedFanNames (record key labelKey)
open NativeCommReachableRoot (Reads)
open LampingReadbackConstruction (ForkKey fork)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def p : ForkKey := .input (.site [.fn] (.fork []))
def q : ForkKey := .input (.site [.arg,.body,.fn] (.fork []))

/-- Decode the actual retained producer IDs at the eight-step public
boundary, before either of the two enabled fan meetings has fired. -/
theorem recovered :
    (record canonical 28 .dupPos).bind fork = some (p,true) ∧
    (record canonical 15 .dupNeg).bind fork = some (q,false) := by decide +kernel

/-- The actual producer front bit agrees with the actual residual request;
this uses the reached-state theorem, not an independent request assumption. -/
theorem negative_nonfront :
    (ResidualRequests.requestAt canonical 15).map (·.front) = some false := by
  obtain ⟨tree,name,request,saved,decoded,actual,_⟩ := NativeRetainedFanNames.resident
    closed (RepeatedTrace.canonical_reachable (fun _ _ _ => false))
    BodyReturnExistingSites.repeated_live.2.2.1 (.inr rfl)
  have hit := recovered.2
  rw [saved,Option.bind_some,decoded] at hit
  have bit : request.front = false := (Prod.mk.inj (Option.some.inj hit)).2
  rw [actual,Option.map_some,bit]

theorem gate : NativeFanPublicTrace.Gate canonical frame :=
  NativeFanPublicTrace.gate_comm_nonfront rfl negative_nonfront

/-- Transfer at precisely the unmodified public edge. The prefix contains
structural interactions and is not incorrectly required to be fan-only. -/
theorem root_equiv (ctx : FanContext.Context (Option ForkKey)) :
    Reads canonical ctx term ↔ Reads after ctx term := by
  obtain ⟨fs,pre,_⟩ := BodyReturnExistingSites.repeated_public_prefix reader
  exact NativeFanPublicTrace.root_equiv_step closed pre
    ⟨RepeatedBirthPublicComm.public_comm,gate⟩ ctx

/-- The source after its outer beta and the two calls, before either inner
x-x beta. The actual keyed reader need not contract those source redexes. -/
def expected : Term := RepeatedSource.beforeInner.erase

theorem expected_shape : expected = .lam (.app (.app (.var 0)
    (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 0))))
    (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 0)))) := rfl

/-- A genuine old read at the eight-step public boundary. -/
theorem old_read : NativeBalancedFanRead.rawRead canonical.net (labelKey canonical) 100 []
    (fun _ => []) (.pin 0) = some expected := by decide +kernel

/-- The new read is derived exclusively from the actual public COMM
preservation theorem and the verified old read. -/
theorem new_read : Reads after (fun _ => []) expected :=
  (root_equiv (fun _ => [])).mp ⟨100,old_read⟩

/-- Keep the eight-step structural prefix in the original public relation;
only its final one-edge fan suffix receives a Gate. Both boundary reads
are concrete consequences, with no readability premise added to the trace. -/
theorem public_read_boundary :
    ∃ fs, Schedule.Trace (SourceTableSemantics.Fires reader RepeatedSource.source)
      fs RepeatedTrace.initial canonical ∧ fs.length = 8 ∧
      NativeFanPublicTrace.CheckedFire reader RepeatedSource.source canonical frame after ∧
      Reads canonical (fun _ => []) expected ∧ Reads after (fun _ => []) expected := by
  obtain ⟨fs,pre,len⟩ := BodyReturnExistingSites.repeated_public_prefix reader
  exact ⟨fs,pre,len,⟨RepeatedBirthPublicComm.public_comm,gate⟩,⟨100,old_read⟩,new_read⟩

end S8S10.PortOrigin.RepeatedBirthPublicRoot
