import S8S10.CompiledForks
import S8S10.HistoryOracleDomain
import S8S10.Problem

namespace S8S10.PortOrigin.IdentityForkRun

open Compiler.CompiledForks (Origin rootLookup)
open Source (Addr subtermAt)

def placement : Placement := fun _ => true
def body : Term := .app (.app (.var 0) (.var 0)) (.var 0)
def source : Term := .app (.lam body) (.lam (.var 0))

theorem closed : source.Closed := by simp [source,body,Term.Closed,Term.Scoped]

private def leftUse : Addr × Endpoint := ([.fn,.fn],.port 4 0)
private def middleUse : Addr × Endpoint := ([.fn,.arg],.port 4 1)
private def rightUse : Addr × Endpoint := ([.arg],.port 3 1)

/-- The right child is itself a fork, carrying two distinct lexical uses. -/
def origin : Origin :=
  ⟨[.fn],body,[leftUse,middleUse,rightUse],.leaf leftUse,.fork 6 (.leaf middleUse) (.leaf rightUse)⟩

theorem fork : rootLookup placement source 5 = some origin := by rfl
theorem owner : origin.owner = ([] : Addr) ++ [.fn] := rfl
theorem redex : subtermAt source [] = some (.app (.lam origin.body) (.lam (.var 0))) := rfl

def initial := refInit placement source
def betaFrame : Frame := ⟨initial.net,2,1,actionOf .lam .app false⟩
def beforeCopy := (⟨2,1,.lam,.app⟩ : Trace.Move).fire initial
def copyFrame : Frame := ⟨beforeCopy.net,7,5,actionOf .lam .dupNeg false⟩
def meeting := (⟨7,5,.lam,.dupNeg⟩ : Trace.Move).fire beforeCopy

private instance (g : Net Tag) (u v : Endpoint) : Decidable (g.HasWire u v) := by
  unfold Net.HasWire
  infer_instance

private instance (g : Net Tag) (p n : Nat) (a b : Tag) : Decidable (ActiveAt nativeSignature g p n a b) := by
  unfold ActiveAt
  infer_instance

theorem syntax_location : (syntaxLocations initial.net [] (.port 0 0) source).lookup (.lambda 7) =
    some [.arg] := by decide +kernel

theorem initial_wire : initial.net.HasWire (.port 7 1) (.port 7 2) := by decide +kernel
theorem copy_wire : beforeCopy.net.HasWire (.port 7 1) (.port 7 2) := by decide +kernel
theorem beta_active : ActiveAt nativeSignature initial.net 2 1 .lam .app := by decide +kernel
theorem copy_active : ActiveAt nativeSignature beforeCopy.net 7 5 .lam .dupNeg := by decide +kernel
theorem base : beforeCopy.net.nextId = 8 := by decide +kernel
theorem active : ActiveAt nativeSignature meeting.net 10 11 .dupPos .dupNeg := by decide +kernel

theorem beta_fire (o : Oracle) : RefFire o initial betaFrame beforeCopy := by
  apply RefFire.fire (rhs := (nativeRhs false .lam .app).getD default) beta_active
  cases o initial 2 1 <;> rfl

theorem copy_fire (o : Oracle) : RefFire o beforeCopy copyFrame meeting := by
  apply RefFire.fire (rhs := (nativeRhs false .lam .dupNeg).getD default) copy_active
  cases o beforeCopy 7 5 <;> rfl

theorem trace (o : Oracle) : Schedule.Trace (RefFire o) [betaFrame,copyFrame] initial meeting :=
  .cons (beta_fire o) (.cons (copy_fire o) .nil)

theorem history : meeting.past = [copyFrame,betaFrame] := rfl

/-- Neither input to the copy has been rewritten since compilation. -/
theorem parents_survive : ∀ f ∈ beforeCopy.past,
    f.positiveId ≠ 7 ∧ f.negativeId ≠ 7 ∧ f.positiveId ≠ 5 ∧ f.negativeId ≠ 5 := by
  intro f mem
  obtain rfl : f = betaFrame := List.mem_singleton.mp mem
  decide

theorem outside : HistoryOracle.locate meeting 10 11 = none := by decide +kernel

end S8S10.PortOrigin.IdentityForkRun
