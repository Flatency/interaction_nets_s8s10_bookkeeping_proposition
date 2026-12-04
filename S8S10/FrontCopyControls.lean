import S8S10.FrontCopyMachine
import S8S10.SpuriousGroupedHalt
import S8S10.TwoCommReadbackExample
import S8S10.KeyedReadObstruction

namespace S8S10.PortOrigin.FrontCopyControls

open GroupedRequestMachine (Node init erase)
open FrontCopyMachine (machine implementation fireAt fireAt_sound)

/-- Pick a principal wire and execute the actual machine rule, including
    its charged ANN/COMM. Reaching the bound returns a finite prefix. -/
def follow : Nat → Net Node → Option (List Charge × Net Node)
  | 0,g => some ([],g)
  | k+1,g => match (GroupedThreeUseRuns.sites g).head? with
    | none => some ([],g)
    | some s => do
      let (c,next) ← fireAt g s.i s.j
      let (cs,h) ← follow k next
      return (c::cs,h)

theorem follow_sound (result : follow k g = some (cs,h)) :
    Schedule.Trace (Fire machine) cs (graphOf g) (graphOf h) := by
  induction k generalizing g cs h with
  | zero => cases result; exact .nil
  | succ k ih =>
    unfold follow at result
    split at result
    · cases result; exact .nil
    · obtain ⟨⟨c,next⟩,edge,rest⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨⟨_,_⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      exact .cons (fireAt_sound edge) (ih tail)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def eager : Placement := fun _ => true

inductive Marking where
  | eager | frozen | mixed
  deriving DecidableEq

def Marking.placement : Marking → Placement
  | .eager => fun _ => true
  | .frozen => allLAPP
  | .mixed => fun p => p.length % 3 != 0

def Marking.steps : Marking → Nat
  | .eager => 36
  | .frozen => 89
  | .mixed => 50

private def church (e : Marking) := follow e.steps (init e.placement TwoCommReadbackExample.source)
private theorem church_ok (e : Marking) : (church e).isSome := by cases e <;> decide +kernel
def churchCharges (e : Marking) := ((church e).get (church_ok e)).1
def churchStop (e : Marking) := ((church e).get (church_ok e)).2

theorem church_run (e : Marking) : Schedule.Trace (Fire machine) (churchCharges e)
    (graphOf (init e.placement TwoCommReadbackExample.source)) (graphOf (churchStop e)) :=
  follow_sound (Option.some_get (church_ok e)).symm

theorem church_terminal (e : Marking) : Schedule.Terminal (PhysStep machine) (graphOf (churchStop e)) := by
  apply PassiveGraph.terminal_of_passive
  cases e <;> decide +kernel

theorem church_costs (e : Marking) : (churchCharges e).length = e.steps ∧
    ((churchCharges e).filter fun c => c.commit.bind Action.pairing == some false).length = (if e = .frozen then 6 else 2) := by
  cases e <;> decide +kernel

theorem church_read (e : Marking) :
    GroupedStackOrder.keyedRead (churchStop e) 80 [] (fun _ => []) (.pin 0) = some (TwoCommReadbackExample.numeral 9) ∧
    Readback.graphRoot? (graphOf (erase (churchStop e))) =
      (if e = .frozen then some (TwoCommReadbackExample.numeral 9) else none) := by
  cases e <;> decide +kernel

theorem church_retained (e : Marking) : RetainedRoot.physical (graphOf (churchStop e)) (TwoCommReadbackExample.numeral 9) := by
  change RetainedRoot.atRoot (graphOf (erase (churchStop e))) _ _
  simp only [RetainedRoot.atRoot,(church_read e).2]
  split
  · simp_all
  · refine ⟨80,?_⟩
    have ids : (((churchStop e).nodes).map Prod.fst).Nodup := by cases e <;> decide +kernel
    rw [GroupedKeyedObservation.representative _ ids]
    exact (church_read e).1

theorem church_maximal (e : Marking) (run : Schedule.MaximalRun (RunStep implementation)
    (start implementation e.placement TwoCommReadbackExample.source TwoCommReadbackExample.closed) outcome) :
    ∃ u, outcome = some (e.steps,u) ∧ u.val = graphOf (churchStop e) ∧
      ∀ v, RetainedRoot.physical u.val v ↔ TwoCommReadbackExample.source.NormalFormOf v := by
  obtain ⟨u,eq,path⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) (church_run e)
    (start implementation e.placement TwoCommReadbackExample.source TwoCommReadbackExample.closed) rfl
  have halt : Schedule.Terminal (RunStep implementation) u := by
    rintro v ⟨c,step⟩
    exact church_terminal e v.val ⟨c,eq ▸ (step : Fire machine u.val c v.val)⟩
  refine ⟨u,by simpa only [(church_costs e).1] using PhysicalSquare.maximal path.steps halt run,eq,?_⟩
  intro v
  rw [eq]
  exact ⟨fun read => RetainedRoot.physical_unique (church_retained e) read ▸ TwoCommReadbackExample.normalizes,
    fun nf => TwoCommReadbackExample.normalizes.unique nf ▸ church_retained e⟩

private def salikh := follow 40 (init eager SalikhmetovSource.source)
private theorem salikh_ok : salikh.isSome := by decide +kernel
def salikhStop := (salikh.get salikh_ok).2
def salikhCharges := (salikh.get salikh_ok).1
private def next := fireAt salikhStop 75 68
private theorem next_ok : next.isSome := by decide +kernel

/-- A concrete forty-step prefix on the no-NF source, with an actual
    forty-first enabled step. Finite progress is all this certifies. -/
theorem salikh_prefix : Schedule.Trace (Fire machine) salikhCharges
    (graphOf (init eager SalikhmetovSource.source)) (graphOf salikhStop) ∧ salikhCharges.length = 40 ∧
    ∃ c h, Fire machine (graphOf salikhStop) c (graphOf h) :=
  ⟨follow_sound (Option.some_get salikh_ok).symm,by decide +kernel,
    (next.get next_ok).1,(next.get next_ok).2,fireAt_sound (Option.some_get next_ok).symm⟩

theorem salikh_no_short_halt (path : Schedule.Steps (RunStep implementation) n
    (start implementation eager SalikhmetovSource.source SalikhmetovSource.closed) u)
    (halt : Schedule.Terminal (RunStep implementation) u) : 40 < n := by
  obtain ⟨c,h,one⟩ := salikh_prefix.2.2
  obtain ⟨_,_,long⟩ := GroupedChurchCounterexample.lift_trace (B := implementation)
    (salikh_prefix.1.append (.cons one .nil))
    (start implementation eager SalikhmetovSource.source SalikhmetovSource.closed) rfl
  obtain ⟨_,length,_⟩ := Schedule.completePrefix (PhysicalSquare.live_diamond implementation) path halt long.steps
  simp [salikh_prefix.2.1] at length
  omega

end S8S10.PortOrigin.FrontCopyControls
