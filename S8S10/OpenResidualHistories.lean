import S8S10.OpenWindowFronts
import S8S10.OpenResidualWindow

namespace S8S10.PortOrigin.OpenResidualHistories

open OpenLocalHistory (Window window localWires positive negative shellWindow initial)
open Source (Addr originalY originalZ outerSite innerSite)
open OpenWindowFronts (normalize)
open IdentityOperandCells (mapCells mapPair)

/-- Resolve the variable in the saved source lambda and follow its de Bruijn
    index. A missing or ambiguous variable invalidates the proposed endpoint. -/
def endpoint (w : Window) (i j : Bool) := do
  let [v] := localWires w (positive i) (negative j) | none
  OpenSourceTable.marks w v.occurrence

private def owner (i : Bool) : Development.Mark := ⟨originalY,[outerSite i]⟩
private def variableMark (i j : Bool) : Development.Mark := ⟨originalZ ++ [.body],[outerSite i,innerSite j]⟩

private def valid (s : Development.Marked) := [false,true].all fun i =>
  (shellWindow s i).all fun w => [false,true].all fun j =>
    ((endpoint w i j).map fun (v,b) => (normalize v,b)) == some (variableMark i j,owner i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : FiniteSourceHistory.check valid 12 initial = true := by decide +kernel

private theorem entry (hit : window xs i = some w) (j : Bool) :
    ∃ v, endpoint w i j = some (v,owner i) ∧ normalize v = variableMark i j := by
  obtain ⟨s,reachable,saved⟩ := OpenCopyCoordinates.window_reachable hit
  have ok := List.all_eq_true.mp (FiniteSourceHistory.check_sound checked reachable) i (by cases i <;> simp)
  rw [saved,Option.all_some] at ok
  have row := beq_iff_eq.mp (List.all_eq_true.mp ok j (by cases j <;> simp))
  obtain ⟨⟨v,b⟩,wire,eq⟩ := Option.map_eq_some_iff.mp row
  obtain ⟨hx,rfl⟩ := Prod.mk.inj eq
  exact ⟨v,wire,hx⟩

def read (scripts : Bool → List Addr) (i j : Bool) := (window (scripts i) i).bind fun w => endpoint w i j

def table (g : Net Tag) (pair : ProducerBindingTransport.Key) (scripts : Bool → List Addr) : FanJointWitness.Cells :=
  fun i j => do
    let (v,b) ← OpenResidualSource.coordinates g pair i j
    let leaf ← read scripts v.1 v.2
    let binder ← read scripts b.1 b.2
    return if leaf.2 = binder.2 then [(leaf.1,binder.2)] else []

/-- Raw binder marks are stable in these saved lambdas. Thus comparing the
    two actual owners stays sound even if each came from a different script. -/
theorem across (sx : ∀ i, (window (xs i) i).isSome = true)
    (sy : ∀ i, (window (ys i) i).isSome = true) (g pair) :
    mapCells normalize (table g pair xs) = mapCells normalize (table g pair ys) := by
  have wire {ms : Bool → List Addr} (seen : ∀ i, (window (ms i) i).isSome = true) (i j : Bool) :
      ∃ v, read ms i j = some (v,owner i) ∧ normalize v = variableMark i j := by
    obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp (seen i)
    obtain ⟨v,cell,h⟩ := entry hit j
    exact ⟨v,by simp [read,hit,cell],h⟩
  funext i j
  cases coord : OpenResidualSource.coordinates g pair i j with
  | none => simp [table,mapCells,coord]
  | some sites =>
    obtain ⟨v,b⟩ := sites
    obtain ⟨_,x,hx⟩ := wire sx v.1 v.2
    obtain ⟨_,a,_⟩ := wire sx b.1 b.2
    obtain ⟨_,y,hy⟩ := wire sy v.1 v.2
    obtain ⟨_,c,_⟩ := wire sy b.1 b.2
    by_cases same : owner v.1 = owner b.1 <;> simp [table,coord,mapCells,mapPair,x,a,y,c,same,hx,hy]

end S8S10.PortOrigin.OpenResidualHistories
