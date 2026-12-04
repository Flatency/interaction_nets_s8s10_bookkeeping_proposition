import S8S10.CompleteLineageObservation
import S8S10.NativeCoverageTree
import S8S10.ReferenceIteration

namespace S8S10.PortOrigin.HistoryObserverCounterexample

open Schedule (Trace Steps Terminal)

abbrev I : Term := .lam (.var 0)
abbrev K : Term := .lam (.lam (.var 1))
def program : Term := .app I (.app I I)
def mixed (p : List Branch) : Bool := p == [.arg]
def start := refInit mixed program
abbrev o := TotalProducerPolicy.oracle (compileRoot mixed program) (CompleteKeySpecification.seed mixed program)
  (fun _ _ => false)

private def rotation : PortOrigin.Trace.Move := ⟨1,0,.lapp,.nfrcNeg⟩
private def beta : PortOrigin.Trace.Move := ⟨4,3,.lam,.app⟩
private def first (rotateFirst : Bool) := if rotateFirst then rotation else beta
private def second (rotateFirst : Bool) := if rotateFirst then beta else rotation
private def one (side : Bool) := NativeCoverageTree.next o start (first side)
private def two (side : Bool) := NativeCoverageTree.next o (one side) (second side)
def last (side : Bool) := Nat.repeat (ReferenceDriver.tick o) 3 (two side)
def frames (side : Bool) := (last side).past.reverse

theorem closed : program.Closed := ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩

/-- The two initially independent sites are the root demand rotation and
    the beta at the operand application. After either one, the other remains. -/
theorem sites (side : Bool) :
    first side ∈ First.moves start.net ∧ second side ∈ First.moves (one side).net := by
  cases side <;> decide +kernel

theorem trace (side : Bool) : Trace (RefFire o) (frames side) start (last side) := by
  have a : RefStep o start (one side) := ⟨_,NativeCoverageTree.next_fire (sites side).1⟩
  have b : RefStep o (one side) (two side) := ⟨_,NativeCoverageTree.next_fire (sites side).2⟩
  obtain ⟨_,three⟩ := ReferenceDriver.repeat_prefix o 3 (two side)
  obtain ⟨fs,path,_⟩ := (Steps.cons a (.cons b three)).labels
  change Trace (RefFire o) fs start (last side) at path
  rwa [show frames side = fs by simp [frames,FixedReference.past_of_trace path,start,refInit]]

theorem stop (side : Bool) : Terminal (RefStep o) (last side) := by
  apply ReferenceDriver.next_none.mp
  apply Option.isNone_iff_eq_none.mp
  cases side <;> decide +kernel

private def rotAction := actionOf .lapp .nfrcNeg false
private def betaAction := actionOf .lam .app false

theorem actions (side : Bool) :
    (frames side).map Frame.action =
      (if side then [rotAction,betaAction] else [betaAction,rotAction]) ++
        [betaAction,actionOf .lam .nfrcNeg false,actionOf .nfrcPos .nfrcNeg false] := by
  cases side <;> decide +kernel

/-- All five firings are ordinary, so the example is available for *any*
    reader or total raw oracle without making a single fan claim. -/
theorem arbitrary (side : Bool) (reader : SourceTableSemantics.Reader) (other : Oracle) :
    Trace (RefFire other) (frames side) start (last side) ∧
    Trace (SourceTableSemantics.Fires reader program) (frames side) start (last side) ∧
    Terminal (RefStep other) (last side) := by
  have plain : ∀ f ∈ frames side, f.action.pairing = none := by
    intro f mem
    have h := List.mem_map_of_mem (f := Frame.action) mem
    rw [actions] at h
    cases side <;> simp only [Bool.false_eq_true,if_false,if_true,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at h <;> rcases h with h|h|h|h|h <;> rw [h] <;> rfl
  have admitted {r z fs} (path : Trace (RefFire o) fs r z) (ordinary : ∀ f ∈ fs, f.action.pairing = none) :
      Trace (SourceTableSemantics.Fires reader program) fs r z := by
    induction path with
    | nil => exact .nil
    | cons edge tail ih =>
      refine .cons (SourceTableSemantics.of_justified edge ?_) (ih (fun f h => ordinary f (.tail _ h)))
      intro b hit
      rw [ordinary _ (.head _)] at hit
      contradiction
  exact ⟨FixedReference.switch_trace (trace side) plain other,admitted (trace side) plain,
    (ref_terminal_iff ..).mpr ((ref_terminal_iff ..).mp (stop side))⟩

/-- A single-valued observer permitted by the type alone. It reads just
    the action type of the first chronological event and never uses node IDs. -/
def answer (r : RefState) : Term :=
  if (r.past.getLast?.map Frame.action) = some rotAction then I else K

def observer : ReferenceObservation where
  denotes r v := answer r = v
  unique := fun a b => a.symm.trans b

theorem separates :
    CompleteKeySpecification.decorated mixed program (last true) =
      CompleteKeySpecification.decorated mixed program (last false) ∧
    (∀ fuel, LineageRootObservation.atFuel (last true) fuel = LineageRootObservation.atFuel (last false) fuel) ∧
    observer.denotes (last true) I ∧ observer.denotes (last false) K ∧ ¬ observer.denotes (last false) I := by
  have graph := (TotalProducerPolicy.completed_events
    (r := start) (g := compileRoot mixed program) (base := CompleteKeySpecification.seed mixed program)
    (choose := fun _ _ => false) (compileRoot_wellFormed mixed program closed)
    (trace true) (trace false) (stop true) (stop false)).1
  have same := (CompleteLineageObservation.decorated_across closed (trace true).steps (trace false).steps graph).1
  refine ⟨graph,same,?_,?_,?_⟩ <;> unfold observer <;> dsimp only <;> decide +kernel




theorem native_net : (last true).net = (last false).net := by
  apply (Net.mk.injEq ..).mpr
  decide +kernel

theorem correct_read : program.NormalFormOf I ∧ ∀ side, LineageRootObservation.atFuel (last side) 4 = some I := by
  refine ⟨⟨.step (.contract (.var 0) _) (.step (.contract (.var 0) _) (.refl _)),rfl⟩,?_⟩
  intro side
  cases side <;> decide +kernel

/-- No relation on the complete decorated terminal graph represents this
    chronology-sensitive observer even for the two displayed final states. -/
theorem no_factor (D : Graph (TotalProducerPolicy.Node CompiledSiteNames.Name) → Term → Prop) :
    ¬ ∀ side v, D (CompleteKeySpecification.decorated mixed program (last side)) v ↔ observer.denotes (last side) v := by
  intro agree
  have hit := (agree true I).mpr separates.2.2.1
  rw [separates.1] at hit
  exact separates.2.2.2.2 ((agree false I).mp hit)

end S8S10.PortOrigin.HistoryObserverCounterexample
