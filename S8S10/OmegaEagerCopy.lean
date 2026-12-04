import S8S10.DynamicCopySockets
import S8S10.GroupedIncidenceReport
import S8S10.OmegaEagerReaderGap

namespace S8S10.PortOrigin.OmegaEagerCopy

open Lamping
open Source (Addr)
open Development (Mark)
open OmegaDynamicSource (call parents spread crossFork arm)
open OmegaLampingProducerPorts (state history leaf)
open ReferenceExamples (omega)
open ProducerBindingTransport (Key key)
open SocketCausality (Tree)
open DynamicCopySockets (request application pin root event cells Pin)
open DynamicBinderPorts (Fork)
open OmegaGenerationReport (wire steps)
open SourceMarkWords (address? code)
open FiniteSourceHistory (run initial)
open LampingSourceTableReader (markings)

def appOut (slot : Nat) (x y : Tree) := Tree.output (actionOf .dupPos .app false) slot x y

def appTree : Nat → Tree
  | 0 => .input (.application [.arg,.body])
  | k+1 => appOut 1 (crossFork (parents k) 2) (appTree k)

def pair (k : Nat) (operand : Bool) : Key :=
  let p := parents k
  let f := fun slot => appOut slot (crossFork p 2) (appTree k)
  if operand then (crossFork p 3, f 2) else (f 3,spread p 3)

private abbrev g (A : Placement) := compileRoot A omega
private theorem fork_at (A : Placement) (k : Nat) : request (g A) (parents k).request = some (call k).fn.ports := by
  cases k with
  | zero =>
    change ((DynamicBinderPorts.decode (g A) (parents 0).request).bind _) = _
    rw [(OmegaDynamicSource.correspondence A 0).1]; rfl
  | succ k =>
    change ((DynamicBinderPorts.decode (g A) (parents (k+1)).request).bind _) = _
    rw [(OmegaDynamicSource.correspondence A (k+1)).1]; rfl

private theorem spread_move (A : Placement) (k : Nat) (b : Bool) :
    request (g A) (spread (parents k) (if b then 3 else 2)) = some (call k).fn.ports := by
  cases b <;>
    change ((request (g A) (parents k).request).map (DynamicCopySockets.reorder · ⟨false,true⟩)) = _ <;>
    rw [fork_at] <;> rfl

private theorem comm_move (A : Placement) (k : Nat) (b : Bool) :
    request (g A) (crossFork (parents k) (if b then 3 else 2)) = some (call k).fn.ports := by
  have h : request (g A) (spread (parents k) 2) = some _ := spread_move A k false
  cases b <;>
    change ((request (g A) (spread (parents k) 2)).map (DynamicCopySockets.reorder · ⟨false,true⟩)) = _ <;>
    rw [h] <;> rfl

theorem app_mark (A : Placement) (k : Nat) :
    application (g A) (appTree k) = some (call k).arg.appMark := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((request (g A) (crossFork (parents k) 2)).bind fun q =>
      (application (g A) (appTree k)).bind fun m => some (Lineage.inserted (q.uses.get true) m)) = _
    rw [show request (g A) (crossFork (parents k) 2) = some _ from comm_move A k false,ih]; rfl

theorem mover (A : Placement) (k : Nat) (operand : Bool) :
    request (g A) (pair k operand).1 = some (call k).fn.ports := by
  cases operand with
  | false =>
    change ((request (g A) (crossFork (parents k) 2)).map (DynamicCopySockets.reorder · ⟨false,true⟩)) = _
    rw [show request (g A) (crossFork (parents k) 2) = some _ from comm_move A k false]; rfl
  | true => exact comm_move A k true

/-- The APP, LAM and COMM sides recover their respective old focus. The APP
    body target is reached from its return edge or directly from the lambda.
    The operand is independently identified from the APP and the fork. -/
theorem pins (A : Placement) (k : Nat) (operand i : Bool) :
    let c := call k
    let P (obj : Mark) (path : Addr) : Pin := ⟨c.fn.ports.owner,c.fn.ports.uses.get i,obj,path⟩
    pin (g A) (pair k operand).1 i =
      some (if operand then P (c.arg.ports.uses.get true) [] else P c.arg.appMark []) ∧
    pin (g A) (pair k operand).2 i =
      some (if operand then P c.arg.appMark [.arg] else P c.arg.ports.owner [.body]) := by
  have co : request (g A) (crossFork (parents k) 2) = some _ := comm_move A k false
  have sp : request (g A) (spread (parents k) 2) = some _ := spread_move A k false
  have dec := OmegaDynamicSource.correspondence A k
  have layout (a : Action) (slot : Nat) (left : Bool) (aux : Nat)
      (h : PropagatedSocket.frontLayout a slot = some (left,aux,⟨false,true⟩)) (x y : Tree) :
      pin (g A) (.output a slot x y) i =
      (request (g A) (if left then x else y)).bind (fun q =>
        (DynamicCopySockets.focus (g A) (if left then y else x) (if left then a.negative else a.positive) aux).bind
          (fun (m,path) => some ⟨q.owner,q.uses.get i,m,path⟩)) := by
    cases i <;> simp [pin,h,Branches.get]
  have ap2 := layout (actionOf .dupPos .app false) 2 true 0 rfl
  have ap3 := layout (actionOf .dupPos .app false) 3 true 1 rfl
  have la := layout (actionOf .lam .dupNeg false) 3 false 1 rfl
  have cm := layout (actionOf .dupPos .dupNeg false) 3 true 1 rfl
  dsimp only [crossFork,spread] at co sp
  cases operand <;> simp [pair,appOut,crossFork,spread,ap2,ap3,la,cm,co,sp,fork_at]
  all_goals simp [actionOf,DynamicCopySockets.focus,app_mark,dec.2.1,dec.2.2]

def region (i operand : Bool) := arm i ++ [.body] ++ (if operand then [.arg] else [])

theorem roots (A : Placement) (k : Nat) (operand i : Bool) :
    root (g A) (state k) (state (k+1)) [] (pair k operand).1 i = some (region i operand) ∧
    root (g A) (state k) (state (k+1)) [] (pair k operand).2 i = some (region i operand) := by
  have src (j : Nat) := FiniteSourceHistory.reach_of_run (OmegaDynamicSource.source_history j)
  have aux (base path : Addr) (obj m : Mark)
      (baseAt : RepeatedSource.markAt (state k) base = some obj)
      (part : [Branch.arg].isPrefixOf (base ++ path) = true)
      (focus : RepeatedSource.markAt (state k) (base ++ path) = some m)
      (born : RepeatedSource.markAt (state (k+1)) (region i operand) =
        some (Lineage.inserted ((call k).fn.ports.uses.get i) m)) :
      (Pin.mk (call k).fn.ports.owner ((call k).fn.ports.uses.get i) obj path).resolve
        (state k) (state (k+1)) [] = some (region i operand) := by
    apply DynamicCopySockets.resolve_of_marks (src k) (src (k+1)) (v := leaf false i) (a := base) (m := m)
    · rfl
    · cases i <;> rfl
    · cases i <;> rfl
    · exact baseAt
    · exact part
    · exact focus
    · exact born
  have ports := pins A k operand i
  simp only [root,ports.1,ports.2,Option.bind_some]
  cases operand with
  | false =>
    constructor
    · apply aux [.arg,.body] [] _ (call k).arg.appMark rfl rfl rfl
      cases i <;> rfl
    · apply aux [.arg] [.body] _ (call k).arg.appMark rfl rfl rfl
      cases i <;> rfl
  | true =>
    constructor
    · apply aux [.arg,.body,.arg] [] _ ((call k).arg.ports.uses.get true) rfl rfl rfl
      cases i <;> rfl
    · apply aux [.arg,.body] [.arg] _ ((call k).arg.ports.uses.get true) rfl rfl rfl
      cases i <;> rfl

/-- The reference table includes the two distinct uses in a copied APP body.
    The operand socket admits only the copied argument use. -/
def expected (k : Nat) (operand : Bool) : FanJointWitness.Cells := fun i j =>
  some (if i = j then (if operand then [wire k i true] else [wire k i false,wire k i true]) else [])

theorem table (A : Placement) (k : Nat) (operand : Bool) :
    markings (state (k+1)) (cells (g A) (pair k operand) (state k) (state (k+1)) []) = expected k operand := by
  funext i j
  have l := (roots A k operand i).1
  have r := (roots A k operand j).2
  have wireAt (i j : Bool) : LampingSourceTableReader.markedPair (state (k+1)) (leaf i j,arm i) = some (wire k i j) := by
    obtain ⟨v,b⟩ := OmegaDynamicSource.bound_marks k i j
    simp only [LampingSourceTableReader.markedPair,v,b,Option.bind_some,leaf,Option.bind_eq_bind]; rfl
  have raw : LampingJoinedPorts.boundRows (state (k+1)).erase
      (fun v _ => (region i operand).isPrefixOf v && (region j operand).isPrefixOf v) =
      (if i = j then (if operand then [(leaf i true,arm i)] else [(leaf i false,arm i),(leaf i true,arm i)]) else []) := by
    change LampingJoinedPorts.boundRows omega _ = _
    cases i <;> cases j <;> cases operand <;> decide
  have row : cells (g A) (pair k operand) (state k) (state (k+1)) [] i j =
      some (LampingJoinedPorts.boundRows (state (k+1)).erase
        (fun v _ => (region i operand).isPrefixOf v && (region j operand).isPrefixOf v)) := by
    unfold cells; rw [l,r]; rfl
  rw [raw] at row
  by_cases eq : i = j
  · subst j; cases operand <;> simp [markings,row,expected,wireAt]
  · simp [markings,row,expected,eq]

private theorem event_iff (A : Placement) (legal : run (initial omega) ps = some s) :
    event (g A) s (pair k operand).1 = some (cut,u) ↔ ps = steps k ∧ cut = [] ∧ u = state (k+1) := by
  let x := spread (parents k) 2
  have named := OmegaLampingProducerPorts.crossing_mover A k
  have equal : event (g A) s (pair k operand).1 = LampingProducerPorts.event (g A) s x := by
    simp [event,mover,LampingProducerPorts.event,x,named]
  rw [equal]; exact OmegaLampingProducerPorts.event_iff named legal

theorem exact_at_base (base : r.initialNet = compileRoot A omega)
    (named : key r p n = some (pair k operand)) :
    DynamicCopySockets.reader omega r p n ps rows ↔ ps = steps (k+1) ∧ rows = expected k operand := by
  have runK := OmegaDynamicSource.source_history k
  have fire := (event_iff (operand := operand) A runK).mpr ⟨rfl,rfl,rfl⟩
  constructor
  · rintro ⟨other,prior,s,cut,u,name,ran,ev,rfl,_,_,rfl⟩
    cases Option.some.inj (name.symm.trans named)
    obtain ⟨rfl,rfl,rfl⟩ := (event_iff A ran).mp (base ▸ ev)
    cases Option.some.inj (ran.symm.trans runK)
    exact ⟨List.replicate_succ'.symm,base ▸ table A k operand⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨pair k operand,steps k,state k,[],state (k+1),named,runK,base ▸ fire,List.replicate_succ',?_,?_,?_⟩
    · refine ⟨history (k+1),OmegaLampingProducerPorts.complete _,?_⟩
      simp [OmegaGenerationReport.history_paths,OmegaGenerationReport.paths,steps,LampingProjection.address]
    · intro i j
      simp [base,cells,(roots A k operand i).1,(roots A k operand j).2]
    · rw [base]; exact (table A k operand).symm

theorem selects (k : Nat) (operand : Bool) : BindingChoice.select (expected k operand) = some true := by
  cases operand <;> rfl


abbrev extended := DynamicCopyExtension.reader

private theorem old_app (g : Net Tag) (x y : Tree) (slot : Nat) :
    DynamicBinderPorts.decode g (appOut slot x y) = none := by
  cases hx : DynamicBinderPorts.decode g x <;> cases hy : DynamicBinderPorts.decode g y <;>
    simp only [appOut,DynamicBinderPorts.decode,hx,hy] <;> rfl

private theorem old_gap (g : Net Tag) (k : Nat) (operand : Bool) :
    LampingPrefixSearch.requests g (pair (k+1) operand) = none ∧
    LampingCommonCut.ports g (pair (k+1) operand) = none := by
  cases operand with
  | false =>
    have missing (x y : Tree) : LampingProducerPorts.movingBinder g (appOut 3 x y) = none := by
      simp only [LampingProducerPorts.movingBinder,old_app]; rfl
    exact ⟨by simp [LampingPrefixSearch.requests,pair,missing],rfl⟩
  | true =>
    constructor
    · simp only [LampingPrefixSearch.requests,pair,↓reduceIte,old_app]
      cases LampingProducerPorts.movingBinder g (crossFork (parents (k+1)) 3) <;> rfl
    · rfl

/-- At each positive generation the old three readers are provably silent.
    In their union with the new reader every successful report, over all
    legal source histories, has this exact script and marked four-port table. -/
theorem extended_at_base (base : r.initialNet = compileRoot A omega)
    (named : key r p n = some (pair (k+1) operand)) :
    extended omega r p n ps rows ↔ ps = steps (k+2) ∧ rows = expected (k+1) operand := by
  have h := old_gap r.initialNet k operand
  exact (DynamicCopyExtension.at_missing ⟨_,named,h.1,h.2⟩).trans (exact_at_base base named)

theorem extended_exact (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (named : key r p n = some (pair (k+1) operand)) :
    extended omega r p n ps rows ↔ ps = steps (k+2) ∧ rows = expected (k+1) operand :=
  extended_at_base (RefState.initialNet_of_steps pre) named

theorem patch (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (named : key r p n = some (pair (k+1) operand)) :
    SourceTableSemantics.Justifies extended omega r p n d ↔ d = true := by
  constructor
  · rintro ⟨_,_,read,sel⟩
    obtain ⟨_,rfl⟩ := (extended_exact pre named).mp read
    exact Option.some.inj (sel.symm.trans (selects ..))
  · rintro rfl
    exact ⟨_,_,(extended_exact pre named).mpr ⟨rfl,rfl⟩,selects ..⟩

theorem grouped_exact (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (named : key r p n = some (pair (k+1) operand)) :
    GroupedIncidenceReport.extended omega r p n ps out ↔ ps = steps (k+2) ∧ out = expected (k+1) operand := by
  have report := (extended_exact (ps := steps (k+2)) (rows := expected (k+1) operand) pre named).mpr ⟨rfl,rfl⟩
  exact (GroupedIncidenceReport.at_previous report).trans (extended_exact pre named)

theorem actual_keys : key OmegaEagerReaderGap.endpoint 29 21 = some (pair 1 false) ∧
    key OmegaEagerReaderGap.endpoint 25 28 = some (pair 1 true) := by decide +kernel

theorem both_live : Schedule.Trace (SourceTableSemantics.Fires extended omega)
    OmegaEagerReaderGap.frames OmegaEagerReaderGap.seed OmegaEagerReaderGap.endpoint ∧
    (HistoryOracle.LiveFan OmegaEagerReaderGap.endpoint 29 21 ∧
      ∀ d, SourceTableSemantics.Justifies extended omega OmegaEagerReaderGap.endpoint 29 21 d ↔ d = true) ∧
    (HistoryOracle.LiveFan OmegaEagerReaderGap.endpoint 25 28 ∧
      ∀ d, SourceTableSemantics.Justifies extended omega OmegaEagerReaderGap.endpoint 25 28 d ↔ d = true) :=
  ⟨SourceTableSemantics.mono_trace (fun old => Or.inl old) OmegaEagerReaderGap.strict_prefix.2.2,
    ⟨OmegaEagerReaderGap.gap.1,fun _ => patch OmegaEagerReaderGap.native.steps actual_keys.1⟩,
    ⟨OmegaEagerReaderGap.second_gap.1,fun _ => patch OmegaEagerReaderGap.native.steps actual_keys.2⟩⟩

/-- The schedule may be certified directly by source reports, with no
    hypothesized oracle. The complete table survives an arbitrary finite
    delay while the same principals are waiting. -/
theorem delay (start : Schedule.Trace (SourceTableSemantics.Fires R omega) hs (refInit A omega) r)
    (later : Schedule.Trace (SourceTableSemantics.Fires Q omega) fs r z)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (p,n))
    (wf : r.net.WellFormed nativeSignature boundary) (live : HistoryOracle.LiveFan r p n)
    (name : key r p n = some (pair (k+1) operand)) :
    HistoryOracle.LiveFan z p n ∧ ∀ ps rows, extended omega z p n ps rows ↔
      ps = steps (k+2) ∧ rows = expected (k+1) operand := by
  obtain ⟨active,same⟩ := DynamicCopyExtension.waiting later skip wf live
  have base := (DynamicCopyExtension.initial_on_trace later).trans (DynamicCopyExtension.initial_on_trace start)
  exact ⟨active,fun _ _ => extended_at_base (A := A) base (same.trans name)⟩

private def move (operand : Bool) : Trace.Move :=
  if operand then ⟨25,28,.dupPos,.dupNeg⟩ else ⟨29,21,.dupPos,.dupNeg⟩

private abbrev ann : Oracle := fun _ _ _ => true
private abbrev start := OmegaEagerReaderGap.endpoint
private def once (b : Bool) := NativeCoverageTree.next ann start (move b)
private def twice (b : Bool) := NativeCoverageTree.next ann (once b) (move (!b))
private def twoFrames (b : Bool) :=
  let f (r : RefState) (m : Trace.Move) := frameOf ann r m.i m.j m.a m.b
  [f start (move b), f (once b) (move (!b))]

/-- Fire the two missing redexes in either order under the strict source
    semantics. Different histories may retain different frame order. -/
theorem both_orders (b : Bool) :
    Schedule.Trace (SourceTableSemantics.Fires extended omega) (OmegaEagerReaderGap.frames ++ twoFrames b)
      OmegaEagerReaderGap.seed (twice b) := by
  have first : move b ∈ First.moves start.net := by cases b <;> decide +kernel
  have second : move (!b) ∈ First.moves (once b).net := by cases b <;> decide +kernel
  have native₁ := NativeCoverageTree.next_fire (o := ann) first
  have native₂ := NativeCoverageTree.next_fire (o := ann) second
  have prove {r z : RefState} {m : Trace.Move} {arg : Bool} (shape : m.a = .dupPos ∧ m.b = .dupNeg)
      (base : r.initialNet = compileRoot OmegaEagerReaderGap.eager omega)
      (named : key r m.i m.j = some (pair 1 arg))
      (next : RefFire ann r (frameOf ann r m.i m.j m.a m.b) z) :
      SourceTableSemantics.Fires extended omega r (frameOf ann r m.i m.j m.a m.b) z := by
    apply SourceTableSemantics.of_justified next
    intro d bit
    have lit : d = true := by simpa [frameOf,actionOf,shape,ann,eq_comm] using bit
    subst d
    exact ⟨_,_,(extended_at_base base named).mpr ⟨rfl,rfl⟩,selects ..⟩
  have kind (i : Bool) : (move i).a = .dupPos ∧ (move i).b = .dupNeg := by cases i <;> exact ⟨rfl,rfl⟩
  have base := RefState.initialNet_of_steps OmegaEagerReaderGap.native.steps
  have e₁ := prove (kind b) base
    (show key start (move b).i (move b).j = some (pair 1 b) by cases b <;> decide +kernel) native₁
  have e₂ := prove (kind (!b)) (native₁.initialNet_eq.trans base)
    (show key (once b) (move (!b)).i (move (!b)).j = some (pair 1 (!b)) by cases b <;> decide +kernel) native₂
  exact both_live.1.append (.cons e₁ (.cons e₂ .nil))

theorem both_orders_grouped (b : Bool) :
    Schedule.Trace (SourceTableSemantics.Fires GroupedIncidenceReport.extended omega)
      (OmegaEagerReaderGap.frames ++ twoFrames b) OmegaEagerReaderGap.seed (twice b) :=
  SourceTableSemantics.mono_trace (fun old => Or.inl old) (both_orders b)

theorem same_graph : graphOf (twice false).net = graphOf (twice true).net :=
  Quot.sound (.order (by decide +kernel) (by decide +kernel))

end S8S10.PortOrigin.OmegaEagerCopy
