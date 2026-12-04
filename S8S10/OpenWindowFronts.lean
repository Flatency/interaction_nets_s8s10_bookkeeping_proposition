import S8S10.OpenCopyCoordinates
import S8S10.LambdaFrontBinding

namespace S8S10.PortOrigin.OpenWindowFronts

open Source (Addr openSource)
open Development (Mark Marked)
open OpenLocalHistory (Window innerFirst window initial shellWindow)
open LambdaFrontBinding (Layout Query)
open IdentityOperandCells (mapPair mapCells)

/-- Keep each address at its first insertion. Membership is all that a
    lambda front inspects; the returned lexical wires keep the original marks. -/
def uses : List Addr → List Addr
  | [] => []
  | a :: rest => a :: (uses rest).filter (· != a)

private theorem mem_uses (a : Addr) (xs : List Addr) : a ∈ uses xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [uses]
  | cons head rest ih => by_cases same : a = head <;> simp [uses,ih,same]

def normalize (m : Mark) := {m with copies := uses m.copies}

private theorem contains_normalize (m : Mark) : (normalize m).copies.contains = m.copies.contains := by
  funext a
  exact Bool.eq_iff_iff.mpr (by simp [normalize,mem_uses])

def accepts (q : Query) (w : Mark × Mark) :=
  w.2.origin == q.owner && w.1.origin == q.leaf && q.owners.any w.2.copies.contains &&
    q.leaves.any w.1.copies.contains && q.context.all w.1.copies.contains

private theorem stable (q : Query) (w : Mark × Mark) : accepts q (mapPair normalize w) = accepts q w := by
  simp only [accepts,mapPair,contains_normalize]
  rfl

def copiedWires (s : Marked) : List (Mark × Mark) :=
  ((FiniteSourceHistory.addresses s).filterMap (IdentityOperandCells.wire s)).filter fun w => !w.2.copies.isEmpty

private theorem filter_wires (s : Marked) (q : Query) : (copiedWires s).filter (accepts q) =
    LambdaFrontBinding.wires s q.owner q.leaf q.owners q.leaves q.context := by
  unfold copiedWires LambdaFrontBinding.wires
  rw [List.filter_filter,List.filter_filterMap]
  apply congrArg (fun f => (FiniteSourceHistory.addresses s).filterMap f)
  funext v
  cases h : IdentityOperandCells.wire s v with
  | none => rfl
  | some w =>
    obtain ⟨x,b⟩ := w
    cases hs : b.copies with
    | nil => simp [accepts,Option.filter,guard,hs]; rfl
    | cons head rest =>
      change (if accepts q (x,b) && !b.copies.isEmpty then some (x,b) else none) =
        ((guard (accepts q (x,b)) : Option Unit).bind fun _ => some (x,b))
      cases test : accepts q (x,b) <;> simp [hs,guard] <;> rfl

def snapshot := (FiniteSourceHistory.run (FiniteSourceHistory.initial openSource) innerFirst).get (by decide)

private def referenceRow (i : Bool) :=
  (((window innerFirst i).get (by cases i <;> decide)).term |> copiedWires).map (mapPair normalize)

private def valid (s : Marked) := [false,true].all fun i =>
  (shellWindow s i).all fun w => (copiedWires w.term).map (mapPair normalize) == referenceRow i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked : FiniteSourceHistory.check valid 12 initial = true := by decide +kernel

private theorem same_row (hit : window xs i = some w) :
    (copiedWires w.term).map (mapPair normalize) = referenceRow i := by
  obtain ⟨_,reach,shell⟩ := OpenCopyCoordinates.window_reachable hit
  have check := List.all_eq_true.mp (FiniteSourceHistory.check_sound checked reach) i (by cases i <;> simp)
  simpa [shell] using check

private theorem both_rows : referenceRow false ++ referenceRow true =
    (copiedWires snapshot).map (mapPair normalize) := by decide +kernel

/-- The source script for one outer use can be chosen independently of the
    other. Missing either window makes the scan undefined. -/
def pool (scripts : Bool → List Addr) := do
  let left ← window (scripts false) false
  let right ← window (scripts true) true
  return copiedWires left.term ++ copiedWires right.term

def table (layout : Layout) (g : Net Tag) (pair : SocketCausality.Tree × SocketCausality.Tree)
    (scripts : Bool → List Addr) : FanJointWitness.Cells := fun i j => do
  let q ← layout g pair i j
  return (← pool scripts).filter (accepts q)

/-- Every reported pair of raw marks comes from a variable and its actual
    binder in one particular saved lambda. No cross-window wire is created. -/
theorem lexical (cell : table layout g pair scripts i j = some ws) (member : z ∈ ws) :
    ∃ side w v b, window (scripts side) side = some w ∧ Source.binderAt w.term.erase v = some b ∧
      RepeatedSource.markAt w.term v = some z.1 ∧ RepeatedSource.markAt w.term b = some z.2 := by
  obtain ⟨q,_,rest⟩ := Option.bind_eq_some_iff.mp cell
  obtain ⟨poolWires,h,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  have raw := (List.mem_filter.mp member).1
  obtain ⟨left,hl,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨right,hr,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  have fromWindow (w : Window) (hz : z ∈ copiedWires w.term) :
      ∃ v b, Source.binderAt w.term.erase v = some b ∧ RepeatedSource.markAt w.term v = some z.1 ∧
        RepeatedSource.markAt w.term b = some z.2 := by
    obtain ⟨v,_,hit⟩ := List.mem_filterMap.mp (List.mem_filter.mp hz).1
    exact ⟨v,IdentityOperandCells.wire_iff.mp hit⟩
  rcases List.mem_append.mp raw with fromLeft | fromRight
  · obtain ⟨v,b,labels⟩ := fromWindow left fromLeft
    exact ⟨false,left,v,b,hl,labels⟩
  · obtain ⟨v,b,labels⟩ := fromWindow right fromRight
    exact ⟨true,right,v,b,hr,labels⟩

private theorem normalized_pool (left : window xs false = some l) (right : window ys true = some r) :
    (copiedWires l.term ++ copiedWires r.term).map (mapPair normalize) = (copiedWires snapshot).map (mapPair normalize) := by
  rw [List.map_append,same_row left,same_row right,both_rows]

/-- All four variable/binder wires remain distinct under normalization,
    including sibling variables with the same binder. -/
theorem distinct_wires (hit : pool scripts = some ws) :
    ws.length = 4 ∧ (ws.map (mapPair normalize)).Nodup := by
  obtain ⟨l,left,tail⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r,right,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj eq
  have norm := normalized_pool left right
  have four : (copiedWires snapshot).length = 4 ∧ ((copiedWires snapshot).map (mapPair normalize)).Nodup := by decide +kernel
  refine ⟨?_,norm ▸ four.2⟩
  simpa only [List.length_map,four.1] using congrArg List.length norm

/-- Equality includes the full list of normalized variable/binder pairs
    in each cell and distinguishes missing cells from occupied or empty cells. -/
theorem normalized_table (seen : ∀ i, (window (scripts i) i).isSome = true) (layout : Layout) (g pair) :
    mapCells normalize (table layout g pair scripts) = mapCells normalize (LambdaFrontBinding.scan layout g snapshot pair) := by
  obtain ⟨l,left⟩ := Option.isSome_iff_exists.mp (seen false)
  obtain ⟨r,right⟩ := Option.isSome_iff_exists.mp (seen true)
  have norm := normalized_pool left right
  funext i j
  cases ports : layout g pair i j with
  | none => simp [mapCells,table,LambdaFrontBinding.scan,ports]
  | some q =>
    have filtered := congrArg (List.filter (accepts q)) norm
    simp only [List.filter_map,Function.comp_def,stable] at filtered
    simpa [mapCells,table,LambdaFrontBinding.scan,ports,pool,left,right,← filter_wires] using filtered

theorem choice (seen : ∀ i, (window (scripts i) i).isSome = true) (layout : Layout) (g pair) :
    BindingChoice.select (table layout g pair scripts) = BindingChoice.select (LambdaFrontBinding.scan layout g snapshot pair) := by
  simpa only [IdentityOperandCells.select_mapCells] using congrArg BindingChoice.select (normalized_table seen layout g pair)

inductive Front where
  | direct | residual
  deriving DecidableEq, Repr

def Front.layout : Front → Layout
  | .direct => LambdaFrontBinding.directPorts
  | .residual => LambdaFrontBinding.residualPorts

end S8S10.PortOrigin.OpenWindowFronts
