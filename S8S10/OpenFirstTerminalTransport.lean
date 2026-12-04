import S8S10.FixedReference
import S8S10.OpenTerminalChoice
import S8S10.PortOriginFirst

namespace S8S10.PortOrigin.OpenFirstTerminalTransport

open OpenTerminalChoice (finish captured)
open Trace (openStart)

def annFrame (r : RefState) (i j : Nat) : Frame := ⟨r.net,i,j,actionOf .dupPos .dupNeg true⟩
def ann (r : RefState) (i j : Nat) : RefState :=
  ⟨contract nativeSignature r.net i j .dupPos .dupNeg ((nativeRhs true .dupPos .dupNeg).getD default),
    annFrame r i j :: r.past⟩

theorem fire_ann (pair : ActiveAt nativeSignature r.net i j .dupPos .dupNeg)
    (answer : o r i j = true) : RefFire o r (annFrame r i j) (ann r i j) := by
  have choice : nativeRhs (o r i j) .dupPos .dupNeg = some ((nativeRhs true .dupPos .dupNeg).getD default) := by
    rw [answer]; rfl
  simpa [ann,annFrame,frameOf,answer] using RefFire.fire (oracle := o) pair choice

theorem before_replay (pre : Schedule.Steps (First.Before o) n s r) (other : Oracle) :
    Schedule.Steps (RefStep other) n s r := by
  induction pre with
  | nil => exact .nil
  | cons edge _ ih =>
    obtain ⟨no,_,fire⟩ := edge
    refine .cons ⟨_,FixedReference.switch_nonfan fire ?_ other⟩ ih
    cases fire with
    | @fire i j a b rhs live chosen =>
      have apart : ¬ (a = .dupPos ∧ b = .dupNeg) := by rintro ⟨rfl,rfl⟩; exact no _ _ live
      simp [frameOf,actionOf,apart]

set_option maxRecDepth 100000 in
private theorem one_fan : (finish.past.reverse.map Frame.action).filterMap Action.pairing = [true] := by
  decide +kernel

/-- It suffices that the prefix is executable with constant ANN. Choosing
    this pending fan consumes the sole paired action of the 32-step terminal
    run. One actual suffix then serves *every* future oracle. -/
theorem after_choice (pre : Schedule.Steps (RefStep (FixedReference.oracle true)) n openStart r)
    (pair : ActiveAt nativeSignature r.net i j .dupPos .dupNeg) :
    ∃ hs t, (∀ o : Oracle, Schedule.Trace (RefFire o) hs (ann r i j) t ∧ Schedule.Terminal (RefStep o) t) ∧
      (∀ f ∈ hs, f.action.pairing = none) ∧ graphOf t.net = graphOf finish.net ∧
      ReadsRoot t.net captured ∧ n + 1 + hs.length = 32 := by
  obtain ⟨known,halt,read⟩ := OpenTerminalChoice.capture_path (FixedReference.oracle true) rfl
  obtain ⟨fs,trace,flen⟩ := known.labels
  obtain ⟨gs,other,glen⟩ := pre.labels
  have logged := FixedReference.past_of_trace trace
  change finish.past = fs.reverse ++ [] at logged
  have actual : fs = finish.past.reverse := by simp [logged]
  have spent : (gs.map Frame.action ++ [(annFrame r i j).action]).filterMap Action.pairing =
      (gs.map Frame.action).filterMap Action.pairing ++ [true] := by
    rw [List.filterMap_append]; rfl
  have next := other.append (.cons (fire_ann (o := FixedReference.oracle true) pair rfl) .nil)
  obtain ⟨hs,t,allRuns,fanFree,graph,ls⟩ := FixedReference.complete_after_fans Trace.open_wellFormed.1 trace
    halt next (by simp only [actual,one_fan,List.map_append,List.map_singleton,spent,List.length_append,
      List.length_cons,List.length_nil]; omega)
  have lengths := ls.length_eq
  simp only [List.length_map,List.length_append,flen,glen,List.length_cons,List.length_nil] at lengths
  have output : GraphReadsRoot (graphOf t.net) captured := graph ▸ (show GraphReadsRoot (graphOf finish.net) captured from read)
  exact ⟨hs,t,allRuns,fanFree,graph,output,by omega⟩

theorem first_choice (pre : Schedule.Steps (RefStep o) n openStart r) (first : Trace.NoEarlierFan r)
    (pair : ActiveAt nativeSignature r.net i j .dupPos .dupNeg) :
    ∃ hs t, (∀ other : Oracle, Schedule.Trace (RefFire other) hs (ann r i j) t ∧ Schedule.Terminal (RefStep other) t) ∧
      (∀ f ∈ hs, f.action.pairing = none) ∧ graphOf t.net = graphOf finish.net ∧
      ReadsRoot t.net captured ∧ n + 1 + hs.length = 32 :=
  after_choice (before_replay (First.before_of_history pre first) _) pair

end S8S10.PortOrigin.OpenFirstTerminalTransport
