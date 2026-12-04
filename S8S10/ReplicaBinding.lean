import S8S10.CompiledForkCells

namespace S8S10.PortOrigin.ReplicaBinding

open Source (Addr binderAt subtermAt)
open Development (Marked)
open FiniteSourceHistory (initial step)
open Compiler.CompiledForks (Origin rootLookup)
open CompilerForkPath (arm positions)
open CompiledForkBeta (stamp)

abbrev Wire := Addr × Addr

def binder (cut owner use : Addr) := cut ++ (use ++ owner)

def wire (cut owner use inside : Addr) : Wire :=
  ((binder cut owner use) ++ .body :: inside, binder cut owner use)

/-- The negative replica contributes variables from its selected copies.
    Look up the actual binder of each variable in the marked beta successor,
    then ask if that address is one of the candidate positive binders. -/
private def readVar (u : Marked) (cut owner : Addr) (row : List Addr) (use inside : Addr) : Option Wire := do
  let v := (wire cut owner use inside).1
  let l ← binderAt u.erase v
  guard (row.any fun copy => binder cut owner copy == l)
  return (v,l)

def probe (u : Marked) (cut owner : Addr) (rows : Bool → List Addr) (mask : List Addr)
    (cols : Bool → List Addr) (i j : Bool) : Option (List Wire) :=
  some (mask.flatMap fun w => (cols j).filterMap (readVar u cut owner (rows i) w))

def expected (cut owner : Addr) (uses inside : List Addr) : List Wire :=
  uses.flatMap fun w => inside.map (wire cut owner w)

private theorem binder_selected (cut owner use : Addr) (row : List Addr) :
    (row.any fun copy => binder cut owner copy == binder cut owner use) = row.contains use := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,beq_iff_eq,binder,List.append_cancel_left_eq,List.append_cancel_right_eq,
    List.contains_iff_mem,exists_eq_right]

private theorem read_owned (fire : step s cut = some u)
    (redex : RepeatedLocalHistory.subtree s cut = some (.app am (.lam lm b) a))
    (owned : CopiedSourceBinder.Owns a.erase owner inside)
    (bound : subtermAt b.erase use = some (.var (use.count .body))) :
    readVar u cut owner row use inside =
      if use ∈ row then some (wire cut owner use inside) else none := by
  have lex := (SourceEventCells.lexical fire redex owned bound bound).mpr rfl
  change binderAt u.erase (wire cut owner use inside).1 = some (binder cut owner use) at lex
  simp only [readVar,lex,Option.bind_eq_bind,Option.bind_some,binder_selected]
  by_cases h : use ∈ row <;> simp [h,guard,failure,wire]

private theorem map_of_some {f : α → Option β} {g : α → β} (xs : List α)
    (yes : ∀ x ∈ xs, f x = some (g x)) : xs.filterMap f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons,yes x List.mem_cons_self,List.map_cons]
    exact congrArg (List.cons _) (ih (fun v hv => yes v (List.mem_cons_of_mem _ hv)))

/-- For any legal contextual beta, rows and the negative replica's mask
    may be different. Only copies that belong to both supply lexical wires. -/
theorem cell (fire : step s cut = some u)
    (redex : RepeatedLocalHistory.subtree s cut = some (.app am (.lam lm b) a))
    (masked : ∀ w ∈ mask, subtermAt b.erase w = some (.var (w.count .body)))
    (inner : ∀ j, ∀ p ∈ cols j, CopiedSourceBinder.Owns a.erase owner p) (i j : Bool) :
    probe u cut owner rows mask cols i j =
      some (expected cut owner (mask.filter (rows i).contains) (cols j)) := by
  unfold probe expected
  apply congrArg some
  induction mask with
  | nil => rfl
  | cons w ws ih =>
    have current := masked w List.mem_cons_self
    have rest := ih (fun v hv => masked v (List.mem_cons_of_mem _ hv))
    rw [List.flatMap_cons,rest]
    by_cases h : w ∈ rows i
    · simp only [List.filter_cons,List.contains_iff_mem.mpr h,if_true,List.flatMap_cons]
      congr 1
      apply map_of_some
      intro p hp
      simpa [h] using read_owned (row := rows i) fire redex (inner j p hp) current
    · have empty : (cols j).filterMap (readVar u cut owner (rows i) w) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro p hp
        simpa [h] using read_owned (row := rows i) fire redex (inner j p hp) current
      simp [h,empty]

private theorem partition_filter {id : Nat} (valid : Compiler.CompiledForks.Valid t g id child) (i : Bool) :
    (positions child).filter (arm child i).contains = arm child i := by
  have self (xs : List Addr) : xs.filter xs.contains = xs := List.filter_eq_self.mpr (by simp)
  have apart : ∀ x ∈ arm child false, x ∉ arm child true := valid.separate
  cases i with
  | false =>
    have cross : (arm child true).filter (arm child false).contains = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx h => apart x (List.contains_iff_mem.mp h) hx)
    rw [positions,List.filter_append,self,cross,List.append_nil]
  | true =>
    have cross : (arm child false).filter (arm child true).contains = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx h => apart x hx (List.contains_iff_mem.mp h))
    rw [positions,List.filter_append,self,cross,List.nil_append]

private theorem initial_cell {innerId : Nat}
    (inner : rootLookup A src innerId = some e) (atArg : e.owner = (cut ++ [.arg]) ++ owner)
    (redex : subtermAt src cut = some (.app (.lam body) actual)) (fire : step (initial src) cut = some u)
    (uses : ∀ w ∈ mask, subtermAt body w = some (.var (w.count .body))) (i j : Bool) :
    probe u cut owner rows mask (arm e) i j =
      some (expected cut owner (mask.filter (rows i).contains) (arm e j)) := by
  have ev := CompiledForkCells.valid_lookup inner
  have lam := SourceEventCells.inside_actual redex (atArg ▸ ev.lambda)
  have marked := (CompiledForkBeta.initial_subtree src cut).trans (congrArg _ redex)
  let b := stamp ((cut ++ [.fn]) ++ [.body]) body
  let a := stamp (cut ++ [.arg]) actual
  change RepeatedLocalHistory.subtree (initial src) cut = some (.app ⟨cut,[]⟩ (.lam ⟨cut ++ [.fn],[]⟩ b) a) at marked
  apply cell fire marked
  · simpa only [b,CompiledForkBeta.stamp_erase] using uses
  · intro j p hp
    rw [show a.erase = actual from CompiledForkBeta.stamp_erase ..]
    exact ⟨e.body,lam,CompiledForkCells.valid_arm ev j p hp⟩

/-- The child partitions precisely the true scope of this replica. Read
    every cell from the same legal source reduct, with positive row groups
    and negative copy mask recovered separately. -/
theorem compiled {childId innerId : Nat}
    (child : rootLookup A src childId = some c) (inner : rootLookup A src innerId = some e)
    (atFn : c.owner = cut ++ [.fn]) (atArg : e.owner = (cut ++ [.arg]) ++ owner)
    (redex : subtermAt src cut = some (.app (.lam c.body) actual))
    (selected : arm parent branch = positions c) :
    ∃ u, step (initial src) cut = some u ∧
      (∀ i j, probe u cut owner (arm c) (arm parent branch) (arm e) i j =
        some (expected cut owner (arm c i) (arm e j))) ∧
      BindingChoice.select (probe u cut owner (arm c) (arm parent branch) (arm e)) = some false := by
  have cv := CompiledForkCells.valid_lookup child
  have ev := CompiledForkCells.valid_lookup inner
  have lam := SourceEventCells.inside_actual redex (atArg ▸ ev.lambda)
  obtain ⟨_,u,_,fire,_⟩ := CompiledForkBeta.initial_fork_copy child atFn redex lam
  have masked (w : Addr) (hw : w ∈ arm parent branch) : subtermAt c.body w = some (.var (w.count .body)) := by
    rw [selected,positions,List.mem_append] at hw
    rcases hw with left | right
    · exact CompiledForkCells.valid_arm cv false w left
    · exact CompiledForkCells.valid_arm cv true w right
  have cells (i j : Bool) := initial_cell (rows := arm c) inner atArg redex fire masked i j
  simp only [selected,partition_filter cv] at cells
  rw [selected]
  refine ⟨u,fire,cells,BindingChoice.select_by_occupancy false (fun i j => by simp [cells]) ?_⟩
  intro i j
  rw [BindingChoice.binding,cells,Patch.supports_comm]
  simp only [Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem,iff_true]
  obtain ⟨w,hw⟩ := CompiledForkCells.populated cv i
  obtain ⟨p,hp⟩ := CompiledForkCells.populated ev j
  exact ⟨_,List.mem_flatMap.mpr ⟨w,hw,List.mem_map_of_mem (f := wire cut owner w) hp⟩⟩

/-- Reversing just the negative copy slot leaves all four cells empty.
    The original compiler edge determines which parent mask is correct. -/
theorem compiled_edge {parentId childId innerId : Nat}
    (outer : rootLookup A src parentId = some parent) (child : rootLookup A src childId = some c)
    (inner : rootLookup A src innerId = some e)
    (edge : CompilerForkPath.edge (compileRoot A src) (rootLookup A src) parentId branch childId = true)
    (atFn : c.owner = cut ++ [.fn]) (atArg : e.owner = (cut ++ [.arg]) ++ owner)
    (redex : subtermAt src cut = some (.app (.lam c.body) actual)) :
    ∃ u, step (initial src) cut = some u ∧
      (∀ i j, probe u cut owner (arm c) (arm parent branch) (arm e) i j =
        some (expected cut owner (arm c i) (arm e j))) ∧
      BindingChoice.select (probe u cut owner (arm c) (arm parent branch) (arm e)) = some false ∧
      ∀ i j, probe u cut owner (arm c) (arm parent (!branch)) (arm e) i j = some [] := by
  obtain ⟨p,k,op,ch,_,ownerEq,selected⟩ := CompilerForkPath.edge_spec edge
  obtain rfl := Option.some.inj (op.symm.trans outer)
  obtain rfl := Option.some.inj (ch.symm.trans child)
  obtain ⟨u,fire,rectangle,comm⟩ := compiled child inner atFn atArg redex selected
  refine ⟨u,fire,rectangle,comm,?_⟩
  have pv := CompiledForkCells.valid_lookup outer
  have cv := CompiledForkCells.valid_lookup child
  have atParent := pv.lambda
  rw [ownerEq,cv.lambda] at atParent
  have bodyEq := Term.lam.inj (Option.some.inj atParent)
  have otherUses (w : Addr) (hw : w ∈ arm p (!branch)) :
      subtermAt k.body w = some (.var (w.count .body)) := by
    rw [bodyEq]
    exact CompiledForkCells.valid_arm pv _ _ hw
  intro i j
  rw [initial_cell inner atArg redex fire otherUses]
  have empty : (arm p (!branch)).filter (arm k i).contains = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro w hw h
    have selectedUse := (CompilerForkPath.arm_infix k i).subset (List.contains_iff_mem.mp h)
    rw [← selected] at selectedUse
    cases branch
    · exact pv.separate w selectedUse hw
    · exact pv.separate w hw selectedUse
  rw [empty]
  rfl

end S8S10.PortOrigin.ReplicaBinding
