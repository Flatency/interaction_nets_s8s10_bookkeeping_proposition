import S8S10.SourceEventCells
import S8S10.CompilerForkPath
import S8S10.CompiledForkBeta

namespace S8S10.PortOrigin.CompiledForkCells

open Source (Addr subtermAt)
open Compiler.CompiledForks (Origin Valid rootLookup)
open CompilerForkPath (arm)
open CompiledForkBeta (stamp)
open FiniteSourceHistory (initial step)

variable {id : Nat}

theorem valid_lookup (fork : rootLookup A src id = some d) :
    Valid src ⟨(compileRoot A src).nextId,(compileRoot A src).nodes,(compileRoot A src).wires⟩ id d := by
  have live := (Compiler.CompiledForks.rootLookup_domain A src id).mp (Option.isSome_iff_exists.mpr ⟨d,fork⟩)
  obtain ⟨_,look,valid⟩ := Compiler.CompiledForks.compileRoot_fork A src id live
  exact Option.some.inj (look.symm.trans fork) ▸ valid

theorem valid_arm (h : Valid t g id d) (i : Bool) (p : Addr) (hp : p ∈ arm d i) :
    subtermAt d.body p = some (.var (p.count .body)) := by
  apply h.bound
  rw [List.map_append]
  cases i
  · exact List.mem_append_left _ hp
  · exact List.mem_append_right _ hp

theorem populated (h : Valid t g id d) (i : Bool) : ∃ p, p ∈ arm d i := by
  have nonempty : 0 < (arm d i).length := by
    cases i
    · simpa [arm] using h.split.nonemptyLeft
    · simpa [arm] using h.split.nonemptyRight
  exact List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos nonempty)

private theorem overlap (h : Valid t g id d) (i j : Bool) :
    (∃ p ∈ arm d i, p ∈ arm d j) ↔ i = j := by
  constructor
  · rintro ⟨p,hi,hj⟩
    cases i <;> cases j <;> first | rfl | exact (h.separate p hi hj).elim | exact (h.separate p hj hi).elim
  · rintro rfl
    obtain ⟨p,mem⟩ := populated h i
    exact ⟨p,mem,mem⟩

/-- For an actual compiler fork at a source redex, test an internal lexical
    wire of its argument against *both* compiler arms after substitution.
    The physical splitting rule supplies nonempty, disjoint sets of uses.
    This includes binder trees whose two children have multiple leaves. -/
theorem lexical_split (fork : rootLookup A src id = some d)
    (atFn : d.owner = cut ++ [.fn]) (redex : subtermAt src cut = some (.app (.lam d.body) actual))
    (owned : CopiedSourceBinder.Owns actual owner inside) :
    ∃ u, step (initial src) cut = some u ∧
      (∀ i j, SourceEventCells.probe u cut owner inside (arm d) (arm d) i j =
        some ((arm d i).filter (arm d j).contains)) ∧
      BindingChoice.select (SourceEventCells.probe u cut owner inside (arm d) (arm d)) = some true := by
  have valid := valid_lookup fork
  obtain ⟨body,lam,leaf⟩ := owned
  obtain ⟨_,u,_,fire,_⟩ := CompiledForkBeta.initial_fork_copy fork atFn redex lam
  have marked := (CompiledForkBeta.initial_subtree src cut).trans (congrArg _ redex)
  let b := stamp ((cut ++ [.fn]) ++ [.body]) d.body
  let a := stamp (cut ++ [.arg]) actual
  change RepeatedLocalHistory.subtree (initial src) cut =
    some (.app ⟨cut,[]⟩ (.lam ⟨cut ++ [.fn],[]⟩ b) a) at marked
  have owned' : CopiedSourceBinder.Owns a.erase owner inside := by
    simpa only [a,CompiledForkBeta.stamp_erase] using (show CopiedSourceBinder.Owns actual owner inside from ⟨body,lam,leaf⟩)
  have uses (i : Bool) (p : Addr) (hp : p ∈ arm d i) :
      subtermAt b.erase p = some (.var (p.count .body)) := by
    simpa only [b,CompiledForkBeta.stamp_erase] using valid_arm valid i p hp
  refine ⟨u,fire,SourceEventCells.intersection fire marked owned' uses uses,?_⟩
  exact (SourceEventCells.choice fire marked owned' uses uses true).mpr (fun i j => by simpa using overlap valid i j)

/-- The outer compiler fork indexes copies and the inner compiler fork
    indexes uses of a binder in the actual argument. Every combination has
    a real lexical wire after the contextual substitution. -/
theorem nested_forks {outerId innerId : Nat}
    (outer : rootLookup A src outerId = some d) (inner : rootLookup A src innerId = some e)
    (atFn : d.owner = cut ++ [.fn]) (atArg : e.owner = (cut ++ [.arg]) ++ owner)
    (redex : subtermAt src cut = some (.app (.lam d.body) actual)) :
    ∃ u, step (initial src) cut = some u ∧
      (∀ i j, SourceEventCells.nestedProbe u cut owner (arm d) (arm e) i j =
        some (SourceEventCells.pairs (arm d i) (arm e j))) ∧
      BindingChoice.select (SourceEventCells.nestedProbe u cut owner (arm d) (arm e)) = some false := by
  have outerValid := valid_lookup outer
  have innerValid := valid_lookup inner
  have lam := SourceEventCells.inside_actual redex (atArg ▸ innerValid.lambda)
  obtain ⟨_,u,_,fire,_⟩ := CompiledForkBeta.initial_fork_copy outer atFn redex lam
  let b := stamp ((cut ++ [.fn]) ++ [.body]) d.body
  let a := stamp (cut ++ [.arg]) actual
  have marked := (CompiledForkBeta.initial_subtree src cut).trans (congrArg _ redex)
  change RepeatedLocalHistory.subtree (initial src) cut =
    some (.app ⟨cut,[]⟩ (.lam ⟨cut ++ [.fn],[]⟩ b) a) at marked
  have rows (i : Bool) (v : Addr) (hv : v ∈ arm d i) :
      subtermAt b.erase v = some (.var (v.count .body)) := by
    simpa only [b,CompiledForkBeta.stamp_erase] using valid_arm outerValid i v hv
  have cols (j : Bool) (p : Addr) (hp : p ∈ arm e j) : CopiedSourceBinder.Owns a.erase owner p := by
    rw [show a.erase = actual from CompiledForkBeta.stamp_erase ..]
    exact ⟨e.body,lam,valid_arm innerValid j p hp⟩
  have cells := SourceEventCells.rectangle fire marked rows cols
  refine ⟨u,fire,cells,BindingChoice.select_by_occupancy false (fun _ _ => rfl) ?_⟩
  intro i j
  rw [Patch.supports_comm,BindingChoice.binding,cells]
  simp only [Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem,iff_true]
  obtain ⟨v,hv⟩ := populated outerValid i
  obtain ⟨p,hp⟩ := populated innerValid j
  exact ⟨(v,p),SourceEventCells.mem_pairs.mpr ⟨hv,hp⟩⟩

/-- Use the very same successor to read a crossing and the per-occurrence
    source bindings exposed on its two inner-use branches. Fixing one
    inner occurrence leaves the copy coordinate free on each side. -/
theorem crossing_and_outputs {outerId innerId : Nat}
    (outer : rootLookup A src outerId = some d) (inner : rootLookup A src innerId = some e)
    (atFn : d.owner = cut ++ [.fn]) (atArg : e.owner = (cut ++ [.arg]) ++ owner)
    (redex : subtermAt src cut = some (.app (.lam d.body) actual)) :
    ∃ u, step (initial src) cut = some u ∧
      BindingChoice.select (SourceEventCells.nestedProbe u cut owner (arm d) (arm e)) = some false ∧
      ∀ j, (∃ p, p ∈ arm e j) ∧ ∀ p ∈ arm e j,
        BindingChoice.select (SourceEventCells.probe u cut owner p (arm d) (arm d)) = some true := by
  obtain ⟨u,fire,_,comm⟩ := nested_forks outer inner atFn atArg redex
  have valid := valid_lookup inner
  have lam := SourceEventCells.inside_actual redex (atArg ▸ valid.lambda)
  refine ⟨u,fire,comm,fun j => ⟨populated valid j,?_⟩⟩
  intro p hp
  obtain ⟨u',hit,_,single⟩ := lexical_split outer atFn redex
    (show CopiedSourceBinder.Owns actual owner p from ⟨e.body,lam,valid_arm valid j p hp⟩)
  exact Option.some.inj (hit.symm.trans fire) ▸ single

end S8S10.PortOrigin.CompiledForkCells
