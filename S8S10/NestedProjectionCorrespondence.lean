import S8S10.CopiedSourceBinder
import S8S10.NestedProjectionSpec

namespace S8S10.PortOrigin.NestedProjectionCorrespondence

open NestedProjectionMeeting (source projection table closed)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace Terminal)
open GroupedReferenceProjection (charge)

def useAt (b : Bool) : Source.Addr := [if b then .arg else .fn]
def substituted := (FiniteSourceHistory.step (FiniteSourceHistory.initial source) []).get (by decide)

/-- Read the de Bruijn binder in the entire actual contractum, so a local
    binder path shared by both windows cannot identify the two lambdas. -/
theorem whole_binding (i j : Bool) :
    Source.binderAt substituted.erase (useAt i ++ [.body,.body]) = some (useAt j) ↔ i = j := by
  let body := CompiledForkBeta.stamp [.fn,.body] (.app (.var 0) (.var 0))
  let arg := CompiledForkBeta.stamp [.arg] projection
  have owned : CopiedSourceBinder.Owns arg.erase [] [.body] := ⟨_,rfl,rfl⟩
  have used (b : Bool) : Source.subtermAt body.erase (useAt b) = some (.var ((useAt b).count .body)) := by
    cases b <;> rfl
  have binding := CopiedSourceBinder.binder_after body arg owned (used i)
  change Source.binderAt (Development.inst body arg).erase (useAt i ++ [.body,.body]) = some (useAt j) ↔ _
  simp only [List.append_nil] at binding
  rw [binding,Option.some.injEq]
  cases i <;> cases j <;> decide

/-- Each occupied cell means precisely that the chosen variable in the
    global source contractum is bound to the chosen copy of the outer lambda. -/
theorem cells_iff_binder (A : Placement) (pre : Steps (RefStep compareRequests) k (refInit A source) r)
    (live : HistoryOracle.LiveFan r p n) (nonempty : moves ≠ [])
    (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial source) moves = some final) (i j : Bool) :
    BindingChoice.binding (table moves r p n) i j ↔
      Source.binderAt substituted.erase (useAt i ++ [.body,.body]) = some (useAt j) := by
  rw [whole_binding]
  unfold BindingChoice.binding
  rw [NestedProjectionMeeting.source_cells pre live nonempty legal]
  cases i <;> cases j <;> decide

theorem physical_prefix (A : Placement)
    (path : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FrontCopyMachine.implementation.initial A source)) target) :
    ∃ fs r, cs = fs.map charge ∧ graphOf (FrontCopyReplay.decode r) = target ∧
      (∀ fallback, Trace (RefFire (NestedProjectionSpec.oracle fallback)) fs (refInit A source) r) ∧
      (∀ fuel, FrontCopyTerminal.atFuel r fuel = GroupedKeyedObservation.atFuel target fuel) ∧
      ∀ t, AmbientCopySpec.reference.denotes r t ↔ AmbientCopySpec.physical target t := by
  have init : FrontCopyReplay.decode (refInit A source) = FrontCopyMachine.implementation.initial A source :=
    FrontCopyReplay.decode_initial A closed
  obtain ⟨fs,r,run,paid,net,bounded,_⟩ := FrontCopyPrefixRead.lift (A := A) closed .nil (init ▸ path)
  exact ⟨fs,r,paid,net,fun fb => (NestedProjectionSpec.traces A fb).mpr run,bounded,fun _ => net ▸ Iff.rfl⟩

/-- Select physical and source-reference schedules independently. Every
    structural step, including demand and erasure, is charged on both. -/
theorem independent_cost (A : Placement)
    (ref : Trace (RefFire (NestedProjectionSpec.oracle fallback)) fs (refInit A source) r)
    (terminalRef : Terminal (RefStep (NestedProjectionSpec.oracle fallback)) r)
    (path : Trace (LiveFire FrontCopyMachine.implementation) cs
      (S8S10.start FrontCopyMachine.implementation A source closed) h)
    (terminalPhysical : Terminal (RunStep FrontCopyMachine.implementation) h) :
    Cost.work (managerCount (FrontCopyMachine.implementation.initial A source)) cs = fs.length ∧
      fs.length = NestedProjectionTerminal.stepsNeeded A := by
  have native := ((NestedProjectionSpec.traces A fallback).mp ref).steps
  have stop := (ref_terminal_iff compareRequests r).mpr ((ref_terminal_iff _ r).mp terminalRef)
  exact ⟨FrontCopyFanRefinement.work_eq_reference closed native stop path terminalPhysical,
    (NestedProjectionTerminal.terminal_read native stop).1⟩

end S8S10.PortOrigin.NestedProjectionCorrespondence
