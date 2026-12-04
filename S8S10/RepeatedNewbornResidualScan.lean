import S8S10.DelayedIdentityCells
import S8S10.RepeatedNextOriginTable

namespace S8S10.PortOrigin.RepeatedNewbornResidualScan

open Source (Addr binderAt)
open Development (Marked Mark)
open RepeatedSource (source siteX siteF innerAfter)
open RepeatedBinderHistory (xBinder)
open FiniteSourceHistory (run initial addresses)
open IdentityOperandCells (Candidates report wire)
open RepeatedNextOriginTable (rows newbornWire)
open DelayedIdentityCells (Wrapping Swaps project strip)

private def endpoint (m : Mark) (origin call : Addr) : Bool :=
  m.origin == origin && m.copies.contains call

/-- The row is selected by the source variable and its call history. The
    column is selected separately by its lexical owner's source and history. -/
def candidates (s : Marked) (use : Bool) : Candidates := fun i j =>
  (addresses s).filter fun p =>
    match wire s p with
    | some (v,b) => endpoint v (siteX use) (siteF i) && endpoint b xBinder.origin (siteF j)
    | none => false

/-- Which copy of the shared syntax a port names is read from the original
    two binders. The candidate scan takes static sites only from these arms. -/
theorem static_sites :
    Source.usesOf source [.fn] = [siteF false,siteF true] ∧
    Source.usesOf source xBinder.origin = [siteX false,siteX true] :=
  RepeatedSource.original_uses

/-- The two call applications use distinct arguments of h and can reduce in either order. -/
def calls : List Addr := [[],innerAfter false,innerAfter true]

theorem call_steps :
    run (initial source) calls = some RepeatedSource.beforeInner := rfl

def occurrence (i use : Bool) : Addr :=
  innerAfter i ++ [Branch.fn,.body,if use then .arg else .fn]

/-- Positions of all hits in the marked whole-term scan. In particular each
    column lookup checks the variable's actual de Bruijn owner. -/
theorem residual_sites (use i j : Bool) :
    candidates RepeatedSource.beforeInner use i j =
      (if i = j then [occurrence i use] else []) := by
  cases use <;> cases i <;> cases j <;> decide +kernel

theorem residual_wire (i use : Bool) :
    binderAt RepeatedSource.beforeInner.erase (occurrence i use) = some (innerAfter i ++ [.fn]) ∧
    wire RepeatedSource.beforeInner (occurrence i use) = some (newbornWire use i) := by
  cases i <;> cases use <;> decide +kernel

theorem residual_report (use : Bool) :
    report source calls (candidates RepeatedSource.beforeInner use) = some (rows (newbornWire use)) := by
  rw [report,call_steps,Option.map_some]
  apply congrArg some
  funext i j
  change IdentityOperandCells.cell _ (candidates _ _ i j) = _
  rw [residual_sites]
  by_cases same : i = j
  · subst j
    simp [rows,IdentityOperandCells.cell,(residual_wire i use).2]
  · simp [same,rows,IdentityOperandCells.cell]

/-- Normalize source marks to the innermost operand's coordinates before
    *finding* candidates in the terminal syntax of the supplied script. -/
def operand : Nat → Marked → Marked
  | 0 => id
  | n + 1 => operand n ∘ strip

/-- The original marks of each wire are retained in the report. Only the
    candidate search projects its inspected marks to operand coordinates. -/
def scan (t : Term) (script : List Addr) (n : Nat) (use : Bool) :=
  (run (initial t) script).bind fun s => report t script (candidates (operand n s) use)

theorem wrapped_run (w : Wrapping t xs u ys n) :
    (run (initial u) ys).map (operand n) = run (initial t) xs := by
  induction w with
  | refl => simp [operand]
  | @wrap _ pre post n inside ih =>
    rw [←ih,←DelayedIdentityCells.decoded_run _ pre post]
    simp [operand,Option.map_map]

/-- The caller chooses no candidate addresses here. Each run scans its own
    actual marked residual tree for the selected physical output use. -/
theorem wrapped_scan (w : Wrapping t xs u ys n) (use : Bool) :
    (scan u ys n use).map (project n) = scan t xs 0 use := by
  unfold scan
  have eq := wrapped_run w
  cases h : run (initial u) ys with
  | none =>
    rw [h] at eq
    rw [←eq]
    rfl
  | some s =>
    rw [h] at eq
    rw [←eq]
    change (report u ys (candidates (operand n s) use)).map (project n) =
      report t xs (candidates (operand n s) use)
    exact DelayedIdentityCells.wrapping_report w _

theorem other_order : Swaps calls [[],innerAfter true,innerAfter false] := by
  exact .swap (.under .body (.arms [Branch.arg] [])) [[]] []

theorem call_table (w : Wrapping source xs u ys n) (order : Swaps calls xs) (use : Bool) :
    (scan u ys n use).map (project n) = some (rows (newbornWire use)) := by
  rw [wrapped_scan w]
  have endEq := (DelayedIdentityCells.swaps_run order (initial source)).symm.trans call_steps
  unfold scan
  rw [endEq]
  change report source xs (candidates RepeatedSource.beforeInner use) = _
  unfold report
  rw [endEq]
  simpa only [report,call_steps] using residual_report use

open Schedule (Trace)
open FrontCopyFanHistory (compareRequests)
open SocketCausality (atNode)
open RepeatedNewbornPin (outputUse)

/-- The positive principal's generating output supplies the static use.
    Every port table from the native newborn proof agrees with the lexical
    scan, including binder identities after all wrapper projections. -/
theorem at_newborn (path : Trace (RefFire compareRequests) fs RepeatedTrace.initial r)
    (comm : ∃ f ∈ fs, f.action.pairing = some false) (live : HistoryOracle.LiveFan r p n)
    (pin : (atNode r p .dupPos).bind outputUse = some use)
    (w : Wrapping source xs t ys k) (order : Swaps calls xs) :
    ∃ hist edges, RepeatedNextOriginTable.Origin r p n hist edges ∧
      ExtendedSourceMachine.Read source r p n hist (rows edges) ∧
      (scan t ys k use).map (project k) = some (rows edges) ∧
      (edges false).2 ≠ (edges true).2 ∧ BindingChoice.select (rows edges) = some true := by
  obtain ⟨hist,edges,orig,read,diff,lookup,sel⟩ := RepeatedNextOriginTable.recover path comm live
  have same := funext (lookup use pin)
  exact ⟨hist,edges,orig,read,same ▸ call_table w order use,diff,sel⟩

def visible (s : Marked) : Bool :=
  [false,true].all fun i => (RepeatedBinderHistory.shellWindow s (RepeatedBinderHistory.positive i)).isSome

private def inspect (s : Marked) : Bool :=
  !visible s || [false,true].all fun use =>
    [false,true].all fun i => [false,true].all fun j =>
      IdentityOperandCells.read s (candidates s use) i j == rows (newbornWire use) i j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : FiniteSourceHistory.check inspect 7 (initial source) = true := by
  decide +kernel

private theorem bit (i : Bool) : i ∈ [false,true] := by cases i <;> decide

/-- A source prefix can stop at any point where both copied lambda shells
    still exist. It need not follow either order of the example call script. -/
theorem reachable_cells (legal : run (initial source) xs = some s) (seen : visible s = true) (use : Bool) :
    IdentityOperandCells.read s (candidates s use) = rows (newbornWire use) := by
  have ok := FiniteSourceHistory.check_sound checked (FiniteSourceHistory.reach_of_run legal)
  simp only [inspect,seen,Bool.not_true,Bool.false_or] at ok
  funext i j
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ (bit use)) _ (bit i)) _ (bit j))

theorem visible_table (w : Wrapping source xs t ys k)
    (legal : run (initial source) xs = some s) (seen : visible s = true) (use : Bool) :
    (scan t ys k use).map (project k) = some (rows (newbornWire use)) := by
  rw [wrapped_scan w]
  simp only [scan,legal,Option.bind_some,operand,id_eq,report,Option.map_some]
  exact congrArg some (reachable_cells legal seen use)

private def inspect_birth (s : Marked) : Bool :=
  (FiniteSourceHistory.redexAddresses s).all fun p =>
    RepeatedRecognition.sourceKey s p != some RepeatedBinderHistory.outerKey ||
      (FiniteSourceHistory.step s p).all fun u =>
        (RepeatedBinderHistory.shellWindow u (RepeatedBinderHistory.positive false)).isNone || visible u

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_birth : FiniteSourceHistory.check inspect_birth 7 (initial source) = true := by
  decide +kernel

/-- Even when the script has already consumed a copied binder, its logged
    source event identifies a prefix with a simultaneous whole-term scan. -/
theorem historical_table (seen : RepeatedBinderHistory.Exposes moves) :
    ∃ pre rest s, moves = pre ++ rest ∧ run (initial source) pre = some s ∧ visible s = true ∧
      ∀ {t ys k}, Wrapping source pre t ys k → ∀ use,
        (scan t ys k use).map (project k) = some (rows (newbornWire use)) := by
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (seen false)
  obtain ⟨pre,cut,rest,s,u,_,split,before,fire,_,key,visibleLeft⟩ := RepeatedBinderHistory.window_event hw
  have found := FiniteSourceHistory.check_sound checked_birth (FiniteSourceHistory.reach_of_run before)
  have atCut := List.all_eq_true.mp found cut (FiniteSourceHistory.mem_redexAddresses.mpr ⟨u,fire⟩)
  have seenBoth : visible u = true := by simpa [key,fire,visibleLeft] using atCut
  have legal : run (initial source) (pre ++ [cut]) = some u := by
    rw [FiniteSourceHistory.run_append]
    change (run RepeatedSource.initial pre).bind _ = _
    rw [before]
    simp [run,fire]
  exact ⟨pre ++ [cut],rest,u,by simpa using split,legal,seenBoth,fun wrapped use => visible_table wrapped legal seenBoth use⟩

/-- At the end of this successful script, the first x binder has already
    been substituted away. Endpoint scanning alone loses that row. -/
theorem consumed_row (use : Bool) :
    (scan source RepeatedBinderHistory.defaultMoves 0 use).bind (fun cells => cells false false) = some [] := by
  cases use <;> decide +kernel

theorem at_native_window (path : Trace (RefFire compareRequests) fs RepeatedTrace.initial r)
    (comm : ∃ f ∈ fs, f.action.pairing = some false) (live : HistoryOracle.LiveFan r p n)
    (pin : (atNode r p .dupPos).bind outputUse = some use) (seen : RepeatedBinderHistory.Exposes moves) :
    ∃ hist edges pre rest s, RepeatedNextOriginTable.Origin r p n hist edges ∧
      ExtendedSourceMachine.Read source r p n hist (rows edges) ∧ moves = pre ++ rest ∧
      run (initial source) pre = some s ∧ visible s = true ∧
      (∀ {t ys k}, Wrapping source pre t ys k →
        (scan t ys k use).map (project k) = some (rows edges)) ∧
      (edges false).2 ≠ (edges true).2 ∧ BindingChoice.select (rows edges) = some true := by
  obtain ⟨hist,edges,orig,read,diff,lookup,sel⟩ := RepeatedNextOriginTable.recover path comm live
  obtain ⟨pre,rest,s,split,legal,both,scanned⟩ := historical_table seen
  have same := funext (lookup use pin)
  exact ⟨hist,edges,pre,rest,s,orig,read,split,legal,both,fun w => same ▸ scanned w use,diff,sel⟩

end S8S10.PortOrigin.RepeatedNewbornResidualScan
