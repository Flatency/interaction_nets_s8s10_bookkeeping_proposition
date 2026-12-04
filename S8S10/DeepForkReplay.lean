import S8S10.DeepForkExample
import S8S10.ForkChainMeeting

namespace S8S10.PortOrigin.DeepForkReplay

open DeepForkExample (placement source initial firstMeeting secondMeeting meeting fireFan fan_step)
open ForkChainMeeting (locate query)
open Schedule (Steps)

/-- The endpoint and the lambda spines come from the physical history.
    Each branch lists its compiler fork and its chosen right/left output. -/
def identification (r : RefState) (p n : Nat) :=
  (locate r p n).map fun m => (m.original,m.branches,m.birth.positiveId,m.birth.negativeId,m.cut)

theorem spines :
    identification firstMeeting 14 15 = some (11,[],11,7,[]) ∧
    identification secondMeeting 18 19 = some (11,[(7,true)],13,9,[]) ∧
    identification meeting 22 23 = some (11,[(7,true),(9,true)],17,10,[]) := ⟨rfl,rfl,rfl⟩

theorem answers :
    query firstMeeting 14 15 = some true ∧ query secondMeeting 18 19 = some true ∧
    query meeting 22 23 = some true := by decide +kernel

theorem old_miss (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) :
    ResidualSourceSpec.query provide meeting 22 23 = none := by
  have old : HistoryOracle.locate meeting 22 23 = none := by decide +kernel
  have direct : IdentityForkOracle.query meeting 22 23 = none := by decide +kernel
  have special : ThreeUseSourceCompletion.residual meeting 22 23 = none := by decide +kernel
  simp [ResidualSourceSpec.query,IdentityForkOracle.combined,HistoryOracle.queryWith,old,direct,special]

def oracle (fallback : Oracle) : Oracle := fun r p n => (query r p n).getD (fallback r p n)

private theorem selected_step (fallback : Oracle) (live : HistoryOracle.LiveFan r p n)
    (selected : query r p n = some true) : RefStep (oracle fallback) r (fireFan true r p n) := by
  simpa only [oracle,selected,Option.getD_some] using fan_step (oracle fallback) live

def committed := fireFan true meeting 22 23

/-- The reference performs all three source-selected interactions, including
    the deepest one. A fallback may vary arbitrarily across histories. -/
theorem replay (fallback : Oracle) : Steps (RefStep (oracle fallback)) 7 initial committed := by
  have pre := DeepForkExample.reached_for (oracle fallback)
    (by simp [oracle,answers.1]) (by simp [oracle,answers.2.1])
  exact pre.snoc (selected_step fallback DeepForkExample.active answers.2.2)

private def altMoves : List Trace.Move :=
  [⟨2,1,.lam,.app⟩,⟨11,7,.lam,.dupNeg⟩,⟨13,9,.lam,.dupNeg⟩]
private def altUpper := Trace.runScript initial altMoves
private def altAfterUpper := fireFan true altUpper 14 15
private def lastSpread : Trace.Move := ⟨17,10,.lam,.dupNeg⟩
private def altMiddle := lastSpread.fire altAfterUpper
def alternate := fireFan true altMiddle 18 19

private instance (g : Net Tag) (p n : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g p n a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

private theorem alt_live :
    ActiveAt nativeSignature altUpper.net 14 15 .dupPos .dupNeg ∧
    ActiveAt nativeSignature altMiddle.net 18 19 .dupPos .dupNeg ∧
    ActiveAt nativeSignature alternate.net 22 23 .dupPos .dupNeg := by decide +kernel

theorem alternate_answers :
    query altUpper 14 15 = some true ∧ query altMiddle 18 19 = some true ∧
    query alternate 22 23 = some true := by decide +kernel

/-- This schedule moves the first ANN ahead of the deepest spread. -/
theorem alternate_reached (fallback : Oracle) :
    Steps (RefStep (oracle fallback)) 6 initial alternate := by
  have pre := Trace.script_reachable (oracle fallback) initial altMoves (by decide +kernel)
  have upper := pre.snoc (selected_step fallback alt_live.1 alternate_answers.1)
  have spread : RefStep (oracle fallback) altAfterUpper altMiddle := by
    refine ⟨_,RefFire.fire (rhs := (nativeRhs false .lam .dupNeg).getD default) ?_ ?_⟩
    · decide +kernel
    · cases oracle fallback altAfterUpper 17 10 <;> rfl
  exact (upper.snoc spread).snoc (selected_step fallback alt_live.2.1 alternate_answers.2.1)

theorem alternate_replay (fallback : Oracle) :
    Steps (RefStep (oracle fallback)) 7 initial (fireFan true alternate 22 23) :=
  (alternate_reached fallback).snoc (selected_step fallback alt_live.2.2 alternate_answers.2.2)

def observed (r : RefState) (p n : Nat) (i j : Bool) := do
  let m ← locate r p n
  ForkChainMeeting.table r p n m [m.cut] (IdentityForkSourceTable.refs m.cut m.fork 0) i j

/-- Every lexical wire agrees, including its occurrence and binder addresses.
    Both traces end at the same source fork after a different firing order. -/
theorem schedules :
    (alternate.past.reverse.map Frame.positiveId) = [2,11,13,14,17,18] ∧
    (meeting.past.reverse.map Frame.positiveId) = [2,11,13,17,14,18] ∧
    identification alternate 22 23 = identification meeting 22 23 ∧
    ∀ i j, observed alternate 22 23 i j = observed meeting 22 23 i j ∧
      observed meeting 22 23 i j = DeepForkExample.table meeting 22 23 i j := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro i j
  cases i <;> cases j <;> decide +kernel

end S8S10.PortOrigin.DeepForkReplay
