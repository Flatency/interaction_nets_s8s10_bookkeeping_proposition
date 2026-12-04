import S8S10.NativePortInduction
import S8S10.BilateralPortGeometry
import S8S10.CheckpointPortDescendants

namespace S8S10.PortOrigin.CommPortBindings

open Source (Addr)
open Development (Marked)
open TotalProducerHistory (Tree)
open CompiledSiteNames (Name)
open CompleteMeetingKeys (vertex)
open CompletePortLamping (Arm PortMap entries table ports)
open LampingResidualOrigins (wire)

abbrev comm := actionOf .dupPos .dupNeg false
abbrev row (p n : Tree Name) (i : Bool) := Tree.output comm i.toNat p n
abbrev column (p n : Tree Name) (j : Bool) := Tree.output comm (2 + j.toNat) p n

/-- An internal grid edge has two incoming auxiliary constraints. A missing
    parent arm is different from two resolved arms with disjoint supports. -/
def joint (left right : Arm) : Arm := do
  let l ← left
  let r ← right
  return fun v a => l v a && r v a

/-- Interpret a past COMM by its actual principal pins. All other producers
    are read by the supplied source interpretation. Recursion follows both
    earlier producers and works for a row or column of another COMM. -/
def inheritArms (base : PortMap) (t : Term) (g : Net Tag) (xs : List Addr) (s : Marked) :
    Tree Name → Bool → Bool → Arm
  | .input name, pol, i => base t g pol (.input name) xs s i
  | .output act slot p n, pol, i =>
    if act = comm then
      if pol then do
        let col ← GroupedResidualPins.commPort act slot
        joint (inheritArms base t g xs s p true i) (inheritArms base t g xs s n false col)
      else do
        let r ← BilateralPortGeometry.row act slot
        joint (inheritArms base t g xs s p true r) (inheritArms base t g xs s n false i)
    else base t g pol (.output act slot p n) xs s i

def map (base : PortMap) : PortMap :=
  fun t g pol name xs s => inheritArms base t g xs s name pol

theorem input (base : PortMap) (n : Name) :
    map base t g pol (.input n) xs s = base t g pol (.input n) xs s := rfl

theorem other (base : PortMap) (h : act ≠ comm) :
    map base t g pol (.output act slot p n) xs s = base t g pol (.output act slot p n) xs s := by
  funext i
  simp [map,inheritArms,h]

theorem row_arm (base : PortMap) (i j : Bool) :
    map base t g false (row p n i) xs s j =
      joint (map base t g true p xs s i) (map base t g false n xs s j) := by
  cases i <;> rfl

theorem column_arm (base : PortMap) (i j : Bool) :
    map base t g true (column p n j) xs s i =
      joint (map base t g true p xs s i) (map base t g false n xs s j) := by
  cases j <;> rfl

/-- The ordered list seen at one wire, with precisely the enumeration and
    multiplicities used by the public four-port table. -/
noncomputable def bindings (s : Marked) (e : Addr → Addr → Prop) (a : Arm) :=
  a.map fun test => entries s e test (fun _ _ => true)

theorem bindings_joint (s : Marked) (e : Addr → Addr → Prop) (l r : Arm) :
    bindings s e (joint l r) = (do return entries s e (← l) (← r)) := by
  cases l with
  | none => rfl
  | some l =>
    cases r with
    | none => rfl
    | some r =>
      classical
      simp [bindings,joint,entries,Bool.and_eq_true,and_assoc]

def atNode (base : PortMap) (t : Term) (r : RefState) (pol : Bool) (id : Nat)
    (xs : List Addr) (s : Marked) (i : Bool) : Arm := do
  let name ← vertex t r id (if pol then .dupPos else .dupNeg)
  map base t r.initialNet pol name xs s i

/-- Read both actual ends in the contracted net. Parents are recovered from
    the live redex of this prefix. For every source cut the resulting lists
    on either end are exactly the parent cell, including absence. -/
theorem at_fire (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = comm) :
    ∃ p n, CompleteMeetingKeys.key t r f.positiveId f.negativeId = some (p,n) ∧
      ∀ i j : Bool,
        vertex t u (f.before.nextId + i.toNat) .dupNeg = some (row p n i) ∧
        vertex t u (f.before.nextId + (2 + j.toNat)) .dupPos = some (column p n j) ∧
        u.net.HasWire (.port (f.before.nextId + i.toNat) (1 + j.toNat))
          (.port (f.before.nextId + (2 + j.toNat)) (1 + i.toNat)) ∧
        ∀ base xs s,
          let left := atNode base t u false (f.before.nextId + i.toNat) xs s j
          let right := atNode base t u true (f.before.nextId + (2 + j.toNat)) xs s i
          let before := ports (map base) t r.initialNet (p,n) xs s
          left = joint (before.positive i) (before.negative j) ∧ right = left ∧
            ∀ e, bindings s e left = table s e before i j := by
  have pos : f.action.positive = .dupPos := congrArg Action.positive act
  have neg : f.action.negative = .dupNeg := congrArg Action.negative act
  have live : HistoryOracle.LiveFan r f.positiveId f.negativeId := by
    cases fire with
    | @fire _ _ a b _ active _ =>
      change a = Tag.dupPos at pos
      change b = Tag.dupNeg at neg
      subst a; subst b
      exact active
  obtain ⟨⟨p,n⟩,named⟩ := CompleteMeetingKeys.total ct pre live
  obtain ⟨hp,hn⟩ := CompleteMeetingKeys.key_iff.mp named
  have hp' : vertex t r f.positiveId f.action.positive = some p := pos ▸ hp
  have hn' : vertex t r f.negativeId f.action.negative = some n := neg ▸ hn
  obtain ⟨_,_,_,_,_,layout⟩ := BilateralPortAncestry.offspring ct pre fire (congrArg Action.pairing act)
  refine ⟨p,n,named,fun i j => ?_⟩
  let grid := (nativeRhs false .dupPos .dupNeg).getD default
  have patch : TotalProducerHistory.rhs f.action = some grid := by rw [act]; rfl
  have nl := NativePortInduction.newborn fire hp' hn' patch
    (show grid.nodes.lookup i.toNat = some .dupNeg by cases i <;> rfl)
  have nr := NativePortInduction.newborn fire hp' hn' patch
    (show grid.nodes.lookup (2 + j.toNat) = some .dupPos by cases j <;> rfl)
  rw [act] at nl nr
  refine ⟨nl,nr,(layout i j).2.2,fun base xs s => ?_⟩
  simp only [atNode,Bool.false_eq_true,↓reduceIte,nl,nr,bind,Option.bind,
    fire.initialNet_eq,ports,row_arm,column_arm]
  exact ⟨trivial,trivial,fun e => bindings_joint s e _ _⟩

/-- Follow a present-day lexical wire back to its two addresses at the
    cut where the arm was read. The upstream residual trace recovers
    both earlier marks even when later substitutions duplicate that wire. -/
def descendant (s : Marked) (ds : List Addr) (arm : Arm) (v a : Addr) : Option Bool := do
  let test ← arm
  let (oldV,oldA) ← wire s ds v a
  return test oldV.1 oldA.1

theorem descendant_joint (s : Marked) (ds : List Addr) (l r : Arm) (v a : Addr) :
    descendant s ds (joint l r) v a =
      (do return (← descendant s ds l v a) && (← descendant s ds r v a)) := by
  cases l <;> cases r <;> cases h : wire s ds v a <;> simp [descendant,joint,h]

/-- A marked descendant at either socket belongs to the parent's actual
    binding list precisely when the inherited arm accepts it. This tests
    the source variable and its binder, not just their original positions. -/
theorem descendant_cell (base : PortMap) (ct : t.Closed)
    (ran : FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some s)
    (parent : wire s ds v a = some ((oldV,x),(oldA,y))) (p n : Tree Name) (i j : Bool) :
    let before := ports (map base) t g (p,n) xs s
    let cell := table s (CompletePortLamping.transported t xs s) before i j
    descendant s ds (map base t g true (column p n j) xs s i) v a = some true ↔
      ∃ ws, cell = some ws ∧ (x,y) ∈ ws := by
  intro before cell
  have marks : RepeatedSource.markAt s oldV = some x ∧ RepeatedSource.markAt s oldA = some y := by
    simp only [wire,LampingResidualOrigins.parent,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def] at parent
    grind
  have lexical := LampingWirePreimages.wire_binds parent
  let rows := table s (CompletePortLamping.transported t xs s) before
  have report : CompletePortLamping.graphReports (map base) t g (p,n) xs rows := ⟨s,ran,rfl⟩
  change _ ↔ ∃ ws, rows i j = some ws ∧ (x,y) ∈ ws
  rw [CompletePortLamping.report_cell ct report ran marks.1 marks.2,column_arm]
  cases left : map base t g true p xs s i <;> cases right : map base t g false n xs s j <;>
    simp [ports,descendant,joint,parent,left,right,lexical]

/-- Split an ordinary finite source history anywhere. Every current
    binding has a single intermediate pair of addresses which gives the
    same answer for every saved auxiliary as reading the entire suffix. -/
theorem checkpoint (first : FiniteSourceHistory.run s ds = some m)
    (last : FiniteSourceHistory.run m es = some u) (bound : Source.binderAt u.erase v = some a) :
    ∃ (midV midA : Addr × Development.Mark),
      wire m es v a = some (midV,midA) ∧ Source.binderAt m.erase midV.1 = some midA.1 ∧
      ∀ arm, descendant s (ds ++ es) arm v a = descendant s ds arm midV.1 midA.1 := by
  obtain ⟨l,hl⟩ := LampingProjection.history_of_run first
  obtain ⟨r,hr⟩ := LampingProjection.history_of_run last
  let start := Lamping.Lambda.Labelled.initLabels (LampingProjection.encode s.erase)
  obtain ⟨mid,left,midEq⟩ := Lamping.Lambda.Labelled.lift_history l.derivation.valid start
    (Lamping.Lambda.Labelled.erase_initLabels _)
  obtain ⟨end_,right,endEq⟩ := Lamping.Lambda.Labelled.lift_history r.derivation.valid mid midEq
  obtain ⟨mv,ma,ov,oa,tail,head,whole,midBound,_⟩ := LampingWirePreimages.checkpoint
    left right (Lamping.Lambda.Labelled.erase_initLabels _) midEq endEq bound
  have back (p : Addr) : LampingProjection.address (p.map LampingProjection.direction) = p := by
    induction p with
    | nil => rfl
    | cons d p ih => cases d <;> exact congrArg (_ :: ·) ih
  simp [hl,hr,List.map_map,Function.comp_def,back] at tail head whole
  exact ⟨mv,ma,tail,midBound,fun arm => by cases arm <;> simp [descendant,whole,head]⟩

/-- Keep an unresolved arm unresolved. A resolved arm admits at a later
    cut exactly the lexical wires whose two preimages passed its test. -/
def carry (s : Marked) (ds : List Addr) (a : Arm) : Arm :=
  a.map fun test v owner => (descendant s ds (some test) v owner).getD false

theorem carry_nil_at (test : Addr → Addr → Bool) (bound : Source.binderAt s.erase v = some a) :
    (descendant s [] (some test) v a).getD false = test v a := by
  obtain ⟨body,q,split,lam,leaf⟩ := LexicalSubterm.binder_iff.mp bound
  have atV : Source.subtermAt s.erase v = some (.var (q.count .body)) := by
    rw [split,LampingProjection.descend lam]; exact leaf
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total s bound).1
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total s bound).2
  simp [descendant,wire,FiniteSourceHistory.run,FiniteSourceHistory.initial_erase,bound,guard,
    LampingResidualOrigins.parent,LampingResidualOrigins.initial_origin atV,
    LampingResidualOrigins.initial_origin lam,hx,hb]

theorem carry_permuted (arm : Arm) {l r : Lamping.Lambda.ParallelHistory (LampingProjection.encode s.erase) dst}
    (perm : Lamping.Lambda.PermEq l r) :
    carry s (l.derivation.paths.map LampingProjection.address) arm =
      carry s (r.derivation.paths.map LampingProjection.address) arm := by
  simp only [carry,descendant,LampingResidualOrigins.wire_permutation perm]

private theorem no_wire (ran : FiniteSourceHistory.run s ds = some u)
    (absent : Source.binderAt u.erase v ≠ some a) : wire s ds v a = none := by
  cases got : wire s ds v a with
  | none => rfl
  | some pair =>
    obtain ⟨⟨q,x⟩,⟨p,y⟩⟩ := pair
    exact (absent ((CheckpointPortDescendants.edge_iff ran).mp ⟨q,p,got⟩).1).elim

theorem carry_joint (s : Marked) (ds : List Addr) (l r : Arm) :
    carry s ds (joint l r) = joint (carry s ds l) (carry s ds r) := by
  cases l with
  | none => rfl
  | some l =>
    cases r with
    | none => rfl
    | some r =>
      apply congrArg some
      funext v a
      cases h : wire s ds v a <;> simp [descendant,h]

theorem carry_append (first : FiniteSourceHistory.run s ds = some m)
    (last : FiniteSourceHistory.run m es = some u) (a : Arm) :
    carry m es (carry s ds a) = carry s (ds ++ es) a := by
  cases a with
  | none => rfl
  | some test =>
    apply congrArg some
    funext v owner
    by_cases bound : Source.binderAt u.erase v = some owner
    · obtain ⟨mv,ma,tail,_,agree⟩ := checkpoint first last bound
      change _ = (descendant s (ds ++ es) (some test) v owner).getD false
      rw [agree]
      simp [descendant,tail]
    · have full : FiniteSourceHistory.run s (ds ++ es) = some u := by
        simp [FiniteSourceHistory.run_append,first,last]
      simp [descendant,no_wire full bound,no_wire last bound]

/-- The two incoming arms may have been observed at different source
    cuts. Reading the newborn wire and then taking a further finite
    suffix agrees with carrying each incoming arm all the way to the end. -/
theorem carry_grid (left : FiniteSourceHistory.run s ps = some m)
    (right : FiniteSourceHistory.run z qs = some m) (tail : FiniteSourceHistory.run m es = some u)
    (l r : Arm) :
    carry m es (joint (carry s ps l) (carry z qs r)) =
      joint (carry s (ps ++ es) l) (carry z (qs ++ es) r) := by
  rw [carry_joint,carry_append left tail,carry_append right tail]

/-- The four wire predicates at both newborn fans are stable under
    permutation-equivalent source developments from their common checkpoint.
    No equality of source scripts or chronological copy words is required. -/
theorem residual_grid (base : PortMap) (s : Marked) (p n : Tree Name) (i j : Bool)
    {l r : Lamping.Lambda.ParallelHistory (LampingProjection.encode s.erase) dst}
    (perm : Lamping.Lambda.PermEq l r) (v a : Addr) :
    let d₁ := l.derivation.paths.map LampingProjection.address
    let d₂ := r.derivation.paths.map LampingProjection.address
    let lhs := map base t g false (row p n i) xs s j
    let rhs := map base t g true (column p n j) xs s i
    descendant s d₁ lhs v a = descendant s d₂ rhs v a ∧
      descendant s d₁ lhs v a =
        (do return (← descendant s d₂ (map base t g true p xs s i) v a) &&
                   (← descendant s d₂ (map base t g false n xs s j) v a)) := by
  dsimp only
  rw [row_arm,column_arm]
  have swap (a' : Arm) : descendant s (l.derivation.paths.map LampingProjection.address) a' v a =
      descendant s (r.derivation.paths.map LampingProjection.address) a' v a := by
    simp only [descendant,LampingResidualOrigins.wire_permutation perm]
  exact ⟨swap _,(swap _).trans (descendant_joint ..)⟩

end S8S10.PortOrigin.CommPortBindings
