import S8S10.NativeFanResidualMatch

namespace S8S10.PortOrigin.NativeFanResidualMatch

open Lamping AG Graph
open NativeFanDynamicResiduals (SiteMap Birth)

private def modes : Schema → List Grid
  | .fanAction .fan .. => [.commPos,.commNeg]
  | .fanAction .lam .. => [.lam]
  | .fanAction .app .. => [.app]
  | _ => []

private def copyOf : Birth → Option Copy
  | .fanActive a => some (.active a)
  | .fanPassive b => some (.passive b)
  | _ => none

def kept (f : Frame) (v : Nat) : Bool :=
  v < f.before.nextId && v != f.positiveId && v != f.negativeId

/-- Read the native predecessor using the recorded fresh base, the
actual native action, and the AG child's physical copy designation.
For COMM both possible orientations are checked against the native slot. -/
def previous (f : Frame) (s : Schema) (v : Nat) (b : Birth) : Option Nat := do
  if b = .kept then return ← if kept f v then some v else none
  guard (f.before.nextId ≤ v)
  let k ← copyOf b
  let c ← (modes s).find? (fun c => f.action == c.action && v - f.before.nextId == c.slot k)
  return c.old f k

theorem previous_child {i j : Nat} {lt : i < j} (c : Grid) (f : Frame) (atGrid : f.action = c.action) (k : Copy) :
    previous f (c.schema i j lt) (c.newborn f k) k.birth = some (c.old f k) := by
  cases c <;> cases k with | active b | passive b =>
    cases b <;> simp [previous,copyOf,Copy.birth,Grid.schema,Grid.newborn,Grid.slot,modes,atGrid,
      Grid.op,Grid.action,Grid.rule,List.find?_cons,ClassicalNativeWires.Rule.tags,guard]

def Copy.flip : Copy → Copy
  | .active a => .active (!a)
  | .passive b => .passive (!b)

theorem previous_other_branch {i j : Nat} {lt : i < j} (c : Grid) (f : Frame) (atGrid : f.action = c.action) (k : Copy) :
    previous f (c.schema i j lt) (c.newborn f k) k.flip.birth = none := by
  cases c <;> cases k with | active b | passive b =>
    cases b <;> simp [previous,copyOf,Copy.birth,Copy.flip,Grid.schema,Grid.newborn,Grid.slot,modes,atGrid,
      Grid.op,Grid.action,Grid.rule,List.find?_cons,ClassicalNativeWires.Rule.tags,guard]

variable {B : Type} [FiniteNames B]

/-- A chronological interleaving of two actual finite reductions. A joint
tick records only their two individual physical steps. The matching reader
checks their actions, birth roles and branch numbers afterwards. -/
inductive History (o : Oracle) : RefState → RefState → List Frame → ActualNet B → ActualNet B → List Schema → Type 1 where
  | start (r : RefState) (g : ActualNet B) : History o r r [] g g []
  | both {r t u g h z fs ss f s} (past : History o r t fs g h ss)
      (fire : RefFire o t f u) (site : SiteMap s h z) : History o r u (fs ++ [f]) g z (ss ++ [s])
  | native {r t u g h fs ss f} (past : History o r t fs g h ss)
      (fire : RefFire o t f u) : History o r u (fs ++ [f]) g h ss
  | classicalStep {r t g h z fs ss s} (past : History o r t fs g h ss)
      (site : SiteMap s h z) : History o r t fs g z (ss ++ [s])

def History.nativeTrace {g h : ActualNet B} (d : History o r t fs g h ss) : Schedule.Trace (RefFire o) fs r t := by
  induction d with
  | start => exact .nil
  | both _ fire _ ih | native _ fire ih => exact ih.append (.cons fire .nil)
  | classicalStep _ _ ih => exact ih

def History.graphRoute {r t fs g h ss} (d : History (B := B) o r t fs g h ss) : NativeFanDynamicResiduals.Route g h ss :=
  match d with
  | .start _ _ => .iso (.refl _)
  | .both past _ site | .classicalStep past site => past.graphRoute.append (.cons site (.iso (.refl _)))
  | .native past _ => past.graphRoute

private def sameNative : Birth → Bool
  | .kept | .croPassive | .braPassive => true
  | _ => false

def History.origin {r t fs g h ss} (d : History (B := B) o r t fs g h ss) (n : Nat) (z : h.Node) : Option Nat :=
  match d with
  | .start _ _ => some n
  | .both past (f := f) (s := s) _ site => do
    let (v,kind) := site.back z
    let old ← previous f s n kind
    past.origin old v
  | .native past (f := f) _ => if kept f n then past.origin n z else none
  | .classicalStep past site =>
    let (v,kind) := site.back z
    if sameNative kind then past.origin n v else none

/-- The start table is consulted only after both independent computations
have reached it. It may name a compiler-selected sharing fan or a previously
registered pair of nodes in arbitrary intermediate graphs. -/
def History.matchNode {g h : ActualNet B} (d : History o r t fs g h ss) (start : Nat → g.Node → Bool)
    (n : Nat) (z : h.Node) : Bool :=
  (d.origin n z).any fun old => start old (d.graphRoute.back z).1

private theorem snoc_back {g h z : ActualNet B} {s : Schema} (old : NativeFanDynamicResiduals.Route g h ss)
    (p : SiteMap s h z) (v : z.Node) :
    (old.append (.cons p (.iso (.refl _)))).back v =
      ((old.back (p.back v).1).1,(old.back (p.back v).1).2 ++ [(p.back v).2]) :=
  old.back_append _ _

variable {g h z : ActualNet B} {s : Schema} {c : Grid} {i j : Nat} {lt : i < j}

/-- A matched parent gives its actual child on the requested branch
without identifying either new node in advance. The other branch fails
even if it has the same root, type, and numerical AG index. -/
theorem History.newborn (d : History o r t fs g h ss) (fire : RefFire o t f u)
    (p : SiteMap (c.schema i j lt) h z) (atGrid : f.action = c.action) (k : Copy) (table : Nat → g.Node → Bool) :
    (d.both fire p).matchNode table (c.newborn f k) (child p k) =
      d.matchNode table (c.old f k) (parent p k) ∧
    (d.both fire p).matchNode table (c.newborn f k) (child p k.flip) = false ∧
    ((d.both fire p).graphRoute.back (child p k)).2 = (d.graphRoute.back (parent p k)).2 ++ [k.birth] := by
  simp [History.matchNode,History.origin,History.graphRoute,child_back,previous_child c f atGrid,
    previous_other_branch c f atGrid,snoc_back]

theorem History.native_kept (d : History o r t fs g h ss) (fire : RefFire o t f u) (keep : kept f n = true)
    (v : h.Node) (table : Nat → g.Node → Bool) : (d.native fire).matchNode table n v = d.matchNode table n v := by
  simp only [History.matchNode,History.origin,keep,if_true]
  rfl

theorem History.classical_kept (d : History o r t fs g h ss) (p : SiteMap s h z) (v : z.Node)
    (through : (p.back v).2 = .kept ∨ (p.back v).2 = .croPassive ∨ (p.back v).2 = .braPassive) (table : Nat → g.Node → Bool) :
    (d.classicalStep p).matchNode table n v = d.matchNode table n (p.back v).1 ∧
    ((d.classicalStep p).graphRoute.back v).2 = (d.graphRoute.back (p.back v).1).2 ++ [(p.back v).2] := by
  have ok : sameNative (p.back v).2 = true := by rcases through with eq | eq | eq <;> rw [eq] <;> rfl
  change _ ∧ ((d.graphRoute.append (.cons p (.iso (.refl _)))).back v).2 = _
  simp only [History.matchNode,History.origin,ok,if_true]
  change ((d.origin n (p.back v).1).any fun old => table old ((d.graphRoute.append (.cons p (.iso (.refl _)))).back v).1) = _ ∧ _
  rw [snoc_back]
  exact ⟨rfl,rfl⟩

def Copy.branch : Copy → Bool | .active a | .passive a => a
def Copy.fromActive : Copy → Bool | .active _ => true | .passive _ => false

private theorem previous_detect (c : Grid) (f : Frame) (atGrid : f.action = c.action) (k l : Copy)
    (hit : previous f (c.schema i j lt) (c.newborn f k) l.birth = some old) :
    old = c.old f k ∧ k.branch = l.branch := by
  cases c <;> cases k with | active a | passive a =>
    cases a <;> cases l with | active b | passive b =>
      cases b <;> simp [previous,copyOf,Copy.birth,Grid.schema,Grid.newborn,Grid.slot,modes,atGrid,
        Grid.op,Grid.action,Grid.rule,List.find?_cons,ClassicalNativeWires.Rule.tags,guard] at hit <;>
        exact ⟨hit.symm,rfl⟩

/-- When the two old parents have separate registrations, the entire 4 by
4 comparison on the fresh native and AG carriers is diagonal. A copy can
be selected from its predecessor without reading any new four-port answer. -/
theorem History.rectangle (d : History o r t fs g h ss) (fire : RefFire o t f u)
    (p : SiteMap (c.schema i j lt) h z) (atGrid : f.action = c.action) (table : Nat → g.Node → Bool)
    (separate : ∀ k l, d.matchNode table (c.old f k) (parent p l) = true → k.fromActive = l.fromActive)
    (k l : Copy) : (d.both fire p).matchNode table (c.newborn f k) (child p l) = true ↔
      k = l ∧ d.matchNode table (c.old f k) (parent p k) = true := by
  constructor
  · intro yes
    cases hp : previous f (c.schema i j lt) (c.newborn f k) l.birth with
    | none => simp [History.matchNode,History.origin,child_back,hp] at yes
    | some old =>
      obtain ⟨rfl,branch⟩ := previous_detect c f atGrid k l hp
      have before : d.matchNode table (c.old f k) (parent p l) = true := by
        simpa [History.matchNode,History.origin,History.graphRoute,child_back,snoc_back,hp] using yes
      have side := separate k l before
      have same : k = l := by cases k <;> cases l <;> simp_all [Copy.branch,Copy.fromActive]
      exact ⟨same,same ▸ before⟩
  · rintro ⟨rfl,old⟩
    exact (d.newborn fire p atGrid k table).1.trans old

theorem History.both_kept (d : History o r t fs g h ss) (fire : RefFire o t f u) (p : SiteMap s h z)
    (v : z.Node) (native : kept f n = true) (ag : (p.back v).2 = .kept) (table : Nat → g.Node → Bool) :
    (d.both fire p).matchNode table n v = d.matchNode table n (p.back v).1 := by
  simp [History.matchNode,History.origin,History.graphRoute,snoc_back,ag,previous,native]

/-- Build a current matching by following its actual ancestors. Each copy
constructor chooses one of the four verified allocations. Single-machine
steps may preserve the native cell or cross AG bracket administration. -/
inductive Cursor {r : RefState} {g : ActualNet B} (table : Nat → g.Node → Bool) :
    {t : RefState} → {h : ActualNet B} → {fs : List Frame} → {ss : List Schema} →
      History o r t fs g h ss → Nat → h.Node → Prop where
  | start (n : Nat) (z : g.Node) (hit : table n z = true) : Cursor table (.start r g) n z
  | copy {h z : ActualNet B} {c : Grid} {i j : Nat} {lt : i < j} {d : History o r t fs g h ss}
      (fire : RefFire o t f u) (site : SiteMap (c.schema i j lt) h z)
      (actual : f.action = c.action) (k : Copy) (old : Cursor table d (c.old f k) (parent site k)) :
      Cursor table (d.both fire site) (c.newborn f k) (child site k)
  | joint {h z : ActualNet B} {s : Schema} {d : History o r t fs g h ss} (fire : RefFire o t f u) (site : SiteMap s h z) (v : z.Node)
      (native : kept f n = true) (untouched : (site.back v).2 = .kept) (old : Cursor table d n (site.back v).1) :
      Cursor table (d.both fire site) n v
  | native {h : ActualNet B} {d : History o r t fs g h ss} (fire : RefFire o t f u) (v : h.Node)
      (untouched : kept f n = true) (old : Cursor table d n v) : Cursor table (d.native fire) n v
  | classicalStep {h z : ActualNet B} {s : Schema} {d : History o r t fs g h ss} (site : SiteMap s h z) (v : z.Node)
      (keeps : (site.back v).2 = .kept ∨ (site.back v).2 = .croPassive ∨ (site.back v).2 = .braPassive)
      (old : Cursor table d n (site.back v).1) : Cursor table (d.classicalStep site) n v

theorem Cursor.found {g h : ActualNet B} {table : Nat → g.Node → Bool} {d : History o r t fs g h ss} {v : h.Node}
    (run : Cursor table d n v) : d.matchNode table n v = true := by
  induction run with
  | start _ _ base => exact base
  | copy fire site actual k _ ih => exact (History.newborn _ fire site actual k table).1.trans ih
  | joint fire site v keep a _ ih => exact (History.both_kept _ fire site v keep a table).trans ih
  | native fire v keep _ ih => exact (History.native_kept _ fire keep v table).trans ih
  | classicalStep site v keep _ ih => exact (History.classical_kept _ site v keep table).1.trans ih

/-- Register the two incoming nodes of the actual steps in their chosen
orientation. Only their old physical names are stored. -/
def parentsTable (c : Grid) (f : Frame) (p : SiteMap (c.schema i j lt) g h) [DecidableEq g.Node]
    (n : Nat) (v : g.Node) : Bool :=
  (n == c.old f (.active false) && v == p.ends.1) || (n == c.old f (.passive false) && v == p.ends.2)

theorem registered_newborns (fire : RefFire o r f t) (p : SiteMap (c.schema i j lt) g h) [DecidableEq g.Node]
    (actual : f.action = c.action) (k l : Copy) :
    ((History.start r g).both fire p).matchNode (parentsTable c f p) (c.newborn f k) (child p l) = true ↔ k = l := by
  have raw : f.positiveId ≠ f.negativeId := by cases fire with | fire enabled _ => exact enabled.1
  have different : c.old f (.active false) ≠ c.old f (.passive false) := by
    cases c <;> first | exact raw | exact Ne.symm raw
  have check (k l : Copy) : parentsTable c f p (c.old f k) (parent p l) = true ↔ k.fromActive = l.fromActive := by
    cases k <;> cases l <;> simp [parentsTable,Copy.fromActive,parent,Grid.old] at different ⊢ <;>
      simp_all [p.ends_ne,Ne.symm p.ends_ne,Ne.symm different]
  have rect := (History.start r g).rectangle fire p actual (parentsTable c f p)
    (fun a b m => (check a b).mp m) k l
  exact rect.trans ⟨And.left,fun eq => ⟨eq,(check k k).mpr rfl⟩⟩

end S8S10.PortOrigin.NativeFanResidualMatch
