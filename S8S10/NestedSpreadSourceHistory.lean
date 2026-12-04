import S8S10.NestedSpreadPhysical
import S8S10.SourceSnapshotOrigins

namespace S8S10.PortOrigin.NestedSpreadSourceHistory

open Source (Addr subtermAt)
open Development (Marked)
open FiniteSourceHistory (addresses initial run step)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open NestedSpreadRecognition (Site locate projection)
open CompilerForkPath (arm)

/-- Collect *current* positions by original use and current de Bruijn
    binder. A surviving use may have moved or acquired further copies. -/
def uses (body : Marked) (absolute : List Addr) :=
  (addresses body).filter fun v =>
    subtermAt body.erase v == some (.var (v.count .body)) &&
      (markAt body v).any (fun m => absolute.contains m.origin)

theorem mem_uses : v ∈ uses b xs ↔ v ∈ addresses b ∧
    subtermAt b.erase v = some (.var (v.count .body)) ∧ ∃ m, markAt b v = some m ∧ m.origin ∈ xs := by
  simp [uses,Option.any_eq_true]

def absolute (m : Site) (b : Bool) := (arm m.fork b).map (fun v => m.fork.owner ++ .body :: v)

/-- The previous moves are ordinary current addresses. Exposure tests
    original syntax anchors, the surviving projection, and whether each
    compiler arm still has a bound occurrence. It does not test a binding
    in the successor or consult a candidate record. -/
structure Exposure (m : Site) (src : Term) (moves : List Addr) (cut : Addr) where
  before : Marked
  body : Marked
  arg : Marked
  appMark : Development.Mark
  lamMark : Development.Mark
  legal : run (initial src) moves = some before
  redex : subtree before cut = some (.app appMark (.lam lamMark body) arg)
  appOrigin : appMark.origin = m.cut
  lamOrigin : lamMark.origin = m.fork.owner
  argOrigin : (markAt arg []).map Development.Mark.origin = some (m.cut ++ [.arg])
  shape : arg.erase = projection
  populated : ∀ i, ∃ v, v ∈ uses body (absolute m i)

/-- Inspect lexical ownership after the selected beta even when the two
    groups now have different paths or multiplicities from their input. -/
def cells (e : Exposure m t moves cut) (u : Marked) :=
  SourceEventCells.probe u cut [] [.body] (fun i => uses e.body (absolute m i)) (fun i => uses e.body (absolute m i))

private theorem separate (valid : Compiler.CompiledForks.Valid t g id' m.fork)
    (hi : v ∈ uses b (absolute m false)) (hj : v ∈ uses b (absolute m true)) : False := by
  obtain ⟨_,_,x,atX,mx⟩ := mem_uses.mp hi
  obtain ⟨_,_,y,atY,my⟩ := mem_uses.mp hj
  cases Option.some.inj (atX.symm.trans atY)
  obtain ⟨p,hp,ep⟩ := List.mem_map.mp mx
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp my
  have same : p = q := by simpa using ep.trans eq.symm
  exact valid.separate p hp (same ▸ hq)

theorem classified (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) (e : Exposure m t moves cut) (fire : step e.before cut = some u) :
    (∀ i j, cells e u i j = some ((uses e.body (absolute m i)).filter (uses e.body (absolute m j)).contains)) ∧
      BindingChoice.select (cells e u) = NestedSpreadTable.query r p n := by
  have valid := CompiledForkCells.valid_lookup (NestedSpreadRecognition.located ct pre hit).1.fork
  have owned : CopiedSourceBinder.Owns e.arg.erase [] [.body] := by rw [e.shape]; exact ⟨_,rfl,rfl⟩
  have bound (i) (v) (hv : v ∈ uses e.body (absolute m i)) := (mem_uses.mp hv).2.1
  refine ⟨SourceEventCells.intersection fire e.redex owned bound bound,?_⟩
  rw [NestedSpreadTable.answer ct pre hit]
  apply (SourceEventCells.choice fire e.redex owned bound bound true).mpr
  intro i j
  simp only [Bool.true_eq_false, false_or]
  constructor
  · rintro ⟨v,hi,hj⟩
    cases i <;> cases j <;> first | rfl | exact (separate valid hi hj).elim | exact (separate valid hj hi).elim
  · rintro rfl
    obtain ⟨v,hv⟩ := e.populated i
    exact ⟨v,hv,hv⟩

/-- Every recognized physical site admits a source observation. An
    arbitrary legal script of disjoint contractions may run before it. -/
theorem after_disjoint (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) (legal : run (initial t) moves = some late)
    (apart : ∀ p ∈ moves, SourceDisjointHistory.Apart p m.cut) :
    ∃ e : Exposure m t moves m.cut, ∃ u, e.before = late ∧ step late m.cut = some u ∧
      BindingChoice.select (cells e u) = some true := by
  have anchor := (NestedSpreadRecognition.located ct pre hit).1
  have valid := CompiledForkCells.valid_lookup anchor.fork
  obtain ⟨early,fire,_,_⟩ := NestedSpreadTable.source_cells ct pre hit
  obtain ⟨u,_,later⟩ := SourceDisjointHistory.run_exchange apart legal fire
  let base := (m.cut ++ [Branch.fn]) ++ [Branch.body]
  let b := CompiledForkBeta.stamp base m.fork.body
  have marked := (SourceDisjointHistory.run_subtree apart legal).trans
    ((CompiledForkBeta.initial_subtree t m.cut).trans (congrArg _ anchor.redex))
  have armMem (i) : ∃ v, v ∈ uses b (absolute m i) := by
    obtain ⟨v,hv⟩ := CompiledForkCells.populated valid i
    have bound := CompiledForkCells.valid_arm valid i v hv
    have node := CompiledForkBeta.mark_stamp m.fork.body base v bound
    refine ⟨v,mem_uses.mpr ⟨SourceMarkWords.address_mem node,?_,_,node,?_⟩⟩
    · simpa [b,CompiledForkBeta.stamp_erase] using bound
    · exact List.mem_map.mpr ⟨v,hv,by simp [base,anchor.owner]⟩
  let e : Exposure m t moves m.cut := ⟨late,b,CompiledForkBeta.stamp (m.cut ++ [Branch.arg]) projection,
    ⟨m.cut,[]⟩,⟨m.cut ++ [Branch.fn],[]⟩,
    legal,marked,rfl,anchor.owner.symm,rfl,CompiledForkBeta.stamp_erase ..,armMem⟩
  exact ⟨e,u,rfl,later,((classified ct pre hit e later).2.trans (NestedSpreadTable.answer ct pre hit))⟩

end S8S10.PortOrigin.NestedSpreadSourceHistory
