import S8S10.InputGraphCopyWindows

namespace S8S10.PortOrigin.IntervalSocketResiduals

open Development (Mark Marked)
open GroupedRequestOrigins (History Request)
open FrozenSocketOrigins (locate)
open CopyScopeHistory (Pins Window)
open ProducerBindingTransport (Key)
open FiniteSourceHistory (step)
open Source (Addr)

structure Socket where
  request : Request
  object : History

structure Sides where
  binder : Socket
  arg : Socket

/-- The positive socket is the binder of a lambda. The negative socket is
    the argument of a frozen application. Both orders come from locate,
    which follows the native patch back from its auxiliary ports. -/
def sides (g : Net Tag) (k : Key) : Option Sides := do
  let .front (.node .lam h) 0 q ← locate g k.1 | none
  let .front (.node .lapp z) 0 v ← locate g k.2 | none
  return ⟨⟨q,h⟩,⟨v,z⟩⟩

/-- A child of an existing request can narrow its parent's interval.
    Inspect the object before this narrowing; it may itself be a copy. -/
structure Base (s : Socket) where
  caller : Mark
  object : Mark
  caller_eq : s.request.owner.marks = [caller]
  object_eq : (s.request.copyBase s.object).marks = [object]

def base (s : Socket) : Option (Base s) := do
  match hc : s.request.owner.marks, ho : (s.request.copyBase s.object).marks with
  | [c], [o] => some ⟨c,o,hc,ho⟩
  | _, _ => none

def Base.uses {s : Socket} (b : Base s) (i : Bool) :=
  (s.request.uses.get i).map fun p => (⟨p,b.caller.copies⟩ : Mark)

def Socket.arm (s : Socket) (i : Bool) := (s.request.through i s.object).marks

theorem arm_eq {s : Socket} (b : Base s) (i : Bool) :
    s.arm i = (b.uses i).map (fun m => Lineage.inserted m b.object) := by
  simpa [Socket.arm,Base.uses,List.map_map,Function.comp_def] using
    GroupedRequestOrigins.through_marks_single s.request i b.caller_eq b.object_eq

def argument (o : Mark) : Mark := ⟨o.origin ++ [.arg],o.copies⟩

theorem argument_inserted (v x : Mark) :
    argument (Lineage.inserted v x) = Lineage.inserted v (argument x) := rfl

structure Input (s : Sides) where
  row : Base s.binder
  col : Base s.arg
  caller : row.caller = col.caller

def inputs (t : Term) (s : Sides) : Option (Input s) := do
  let l ← base s.binder
  let r ← base s.arg
  if h : l.caller = r.caller then
    let .var _ ← Source.subtermAt t (argument r.object).origin | none
    return ⟨l,r,h⟩
  else none

def Input.pins {s : Sides} (d : Input s) : Pins :=
  ⟨d.row.caller,d.row.object,⟨d.row.uses false,d.row.uses true⟩,
    ⟨(d.col.uses false).map (·,argument d.col.object),(d.col.uses true).map (·,argument d.col.object)⟩⟩

def decode (t : Term) (g : Net Tag) (k : Key) : Option Pins := do
  let s ← sides g k
  return (← inputs t s).pins

theorem row_mem {s : Sides} (d : Input s) (h : b ∈ d.row.uses i) : b ∈ d.pins.binders.get i := by
  cases i <;> exact h

theorem col_mem {s : Sides} (d : Input s) (h : v ∈ d.col.uses j) :
    (v,argument d.col.object) ∈ d.pins.variables.get j := by
  cases j <;> exact List.mem_map_of_mem h

/-- Each early request use is transported by the actual marked beta to
    an occurrence read independently on the corresponding native output.
    The variable is the argument child of that output. The comparison
    of uses is a conclusion about lexical ownership for every row/column. -/
theorem residuals {s : Sides} (d : Input s) (w : Window d.pins z cut)
    (fire : step z cut = some u) (row : b ∈ d.row.uses i) (col : v ∈ d.col.uses j) :
    let x := argument d.col.object
    Lineage.inserted b d.row.object ∈ s.binder.arm i ∧
    Lineage.inserted v x ∈ (s.arg.arm j).map argument ∧
    RepeatedSource.markAt u (w.ownerAt b) = some (Lineage.inserted b d.row.object) ∧
    RepeatedSource.markAt u (w.varAt v x) = some (Lineage.inserted v x) ∧
    (Source.binderAt u.erase (w.varAt v x) = some (w.ownerAt b) ↔ v = b) := by
  obtain ⟨binds,atV,atB⟩ := w.wire fire (row_mem d row) (col_mem d col)
  rw [arm_eq d.row,arm_eq d.col]
  exact ⟨List.mem_map_of_mem row,List.mem_map_of_mem (f := argument)
    (List.mem_map_of_mem (f := fun m => Lineage.inserted m _) col),atB,atV,binds⟩

/-- Enumerate the four ordered native output lists, then ask which actual
    variables have the indicated lexical owner in the later snapshot. -/
def physical (s : Sides) (owner : Mark → Option Mark) : FanJointWitness.Cells := fun i j =>
  some ((s.binder.arm i).flatMap fun b => ((s.arg.arm j).map argument).filterMap fun v =>
    if owner v = some b then some (v,b) else none)

private theorem owner_at (ran : FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some u)
    (atV : RepeatedSource.markAt u a = some x) (atB : RepeatedSource.markAt u l = some b) :
    VariablePortReference.owner u x = some b ↔ Source.binderAt u.erase a = some l := by
  have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)
  rw [VariablePortReference.owner_iff ran]
  constructor
  · rintro ⟨v,z,leaf,bind,bound⟩
    have av := Option.some.inj ((SourceMarkWords.address_of_read free atV).symm.trans (SourceMarkWords.address_of_read free leaf))
    have bl := Option.some.inj ((SourceMarkWords.address_of_read free atB).symm.trans (SourceMarkWords.address_of_read free bind))
    exact av ▸ bl ▸ bound
  · exact fun h => ⟨_,_,atV,atB,h⟩

private theorem filter_congr {l : List α} {f g : α → Option β} (eq : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.filterMap_cons,eq x (.head _),ih (fun a h => eq a (.tail _ h))]

private theorem flat_congr {l : List α} {f g : α → List β} (eq : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,eq x (.head _),ih (fun a h => eq a (.tail _ h))]

/-- The list order and multiplicities agree. In particular, filtering
    actual socket residents for real binding in the successor yields the
    same cells as replay of substitution at the earlier request. -/
theorem physical_eq {s : Sides} (d : Input s) (w : Window d.pins z cut)
    (fire : step z cut = some u) (ran : FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some u) :
    physical s (VariablePortReference.owner u) = d.pins.cells := by
  funext i j
  apply congrArg some
  have rowEq : d.pins.binders.get i = d.row.uses i := by cases i <;> rfl
  have colEq : d.pins.variables.get j = (d.col.uses j).map (·,argument d.col.object) := by cases j <;> rfl
  unfold CopyScopeHistory.Pins.probes
  rw [rowEq,colEq,arm_eq d.row,arm_eq d.col]
  simp only [List.flatMap_map,List.map_map,List.filterMap_map,List.filterMap_flatMap,Function.comp_def]
  apply flat_congr
  intro b row
  apply filter_congr
  intro v col
  obtain ⟨_,_,atB,atV,lex⟩ := residuals d w fire row col
  have agree := (owner_at ran atV atB).trans lex
  simp only [CopyScopeHistory.Pins.result,argument_inserted,agree]
  rfl

abbrev reports := InputGraphCopyWindows.computed decode
abbrev combined := DescendantWindowSpec.add InputGraphCopyWindows.allReports reports
abbrev independent := DescendantWindowSpec.add InputGraphCopyWindows.allSource (InputGraphCopyWindows.source decode)

theorem reports_iff (ct : t.Closed) : combined t g k xs w ↔ independent t g k xs w :=
  or_congr (InputGraphCopyWindows.all_iff ct) (InputGraphCopyWindows.reports_iff ct)

end S8S10.PortOrigin.IntervalSocketResiduals
