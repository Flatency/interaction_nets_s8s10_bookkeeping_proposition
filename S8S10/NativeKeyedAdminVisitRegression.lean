import S8S10.NativeKeyedAdmin
import S8S10.Problem

namespace S8S10.PortOrigin.NativeKeyedAdminVisitRegression
open NativeKeyedSkeletonTransport (SocketVisit)
open NativeRetainedFanNames (labelKey)
open DemandSkeletonRead (socket Paired)

private def identity : Term := .lam (.var 0)
private def source : Term := .app identity identity
private def oracle : Oracle := fun _ _ _ => true
private def r := refInit allLAPP source
private def f := frameOf oracle r 1 0 .lapp .nfrcNeg
private def s : RefState :=
  ⟨contract nativeSignature r.net 1 0 .lapp .nfrcNeg
    ((nativeRhs true .lapp .nfrcNeg).getD default), [f]⟩

private theorem wf : r.net.WellFormed nativeSignature [.neg] := by
  unfold Net.WellFormed
  decide +kernel
private theorem fire : RefFire oracle r f s := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

private theorem before (st : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    SocketVisit r.net (labelKey r) (.pin 0,st) [] [] (.port 1 0) st := by
  have hit : SocketVisit r.net (labelKey r) (.port 0 0,st) [] [] (socket .lapp 1 2) st :=
    .here (by decide +kernel) rfl (by unfold Net.HasWire; decide +kernel)
  have mv : NativeBalancedFanRead.rawMove r.net (labelKey r) (.pin 0) st = (.follow (.port 0 0),st) := rfl
  exact .step mv .follow hit

/-- The compiled all-LAPP identity application has a logical result
visit before activation. The general theorem transfers it to the
new eager APP result, with no assumption of a whole successful read. -/
theorem activated_result (st : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    SocketVisit s.net (labelKey s) (.pin 0,st) [] [] (.port 4 2) st := by
  obtain ⟨_,toNew,forward,_⟩ := NativeKeyedAdmin.fire_socket_visits wf fire rfl
  obtain ⟨dest,paired,after⟩ := forward (before st)
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have live : (1,.lapp) ∈ r.net.nodes := by decide +kernel
  obtain ⟨u,new,tag,coords⟩ := DemandSkeletonRead.Paired.from_socket (k := 2) reg live paired
  have newNodes : s.net.nodes = [(2,.lam),(3,.lam),(4,.app),(5,.nfrcNeg)] := rfl
  rw [newNodes] at new
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at new
  have result : dest = .port 4 2 := by
    rcases new with ⟨_,rfl⟩|⟨_,rfl⟩|⟨own,rfl⟩|⟨_,rfl⟩
    · contradiction
    · contradiction
    · simpa [socket,AffineAdminPatch.syntaxSlot,own] using coords
    · contradiction
  exact result ▸ after

end S8S10.PortOrigin.NativeKeyedAdminVisitRegression
