import S8S10.CompiledInput
import S8S10.PortOriginLineage
import S8S10.InterleavedErasureCollision

namespace S8S10.PortOrigin.LineageRootObservation

open Lineage (Input Request Labels)
open Readback (mate label view)

/-- Recover the source and its entry from the actual initial graph. No
    residual rows are supplied: only the input syntax and native frames are
    used to reconstruct the requests. -/
def input? (r : RefState) : Option Input := do
  let g := r.initialNet
  let some (.port n 1) := mate g (.pin 0) | none
  guard (label g n == some .nfrcNeg)
  return ⟨← r.source?,.port n 0,g,[]⟩

theorem input_of_steps (closed : t.Closed) (run : Schedule.Steps (RefStep o) k (refInit A t) r) :
    input? r = some ⟨t,.port 0 0,compileRoot A t,[]⟩ := by
  let g := compileRoot A t
  let seed : Compiler.Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩
  have ext := Compiler.CompiledForks.emit_extends A [] (.port 0 0) seed t
  have tagged : (0,.nfrcNeg) ∈ g.nodes := List.mem_reverse.mpr (ext.nodes (by simp [seed]))
  have wire : g.HasWire (.pin 0) (.port 0 1) := .inl (List.mem_reverse.mpr (ext.wires (by simp [seed])))
  have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed A t closed)
  simp [input?,RefState.initialNet_of_steps run,RefState.source_of_steps closed run,
    ReadbackSockets.mate_of_wire reg wire,ReadbackSockets.label_of_mem reg tagged,guard]

def requests? (r : RefState) : Option Labels := (input? r).map (fun I => Lineage.history I r.past)

def keyAt (book : Labels) (node : Nat) : Option Request := (book.lookup node).bind Lineage.Label.request

structure Cursor (K : Type) where
  env : List Nat
  branches : FanContext.Context K
  sink : Endpoint

inductive Visit (K : Type) where
  | var (index : Nat)
  | lam (body : Cursor K)
  | app (fn arg : Cursor K)
  | hop (next : Cursor K)

/-- Follow syntax wires with the lexical environment, and route fan wires
    using only the branch stack for the request at the visited principal. -/
def visit [DecidableEq K] (g : Net Tag) (keys : Nat → Option K) (c : Cursor K) : Option (Visit K) :=
  match view g c.sink with
  | .binder n => (c.env.finIdxOf? n).map (fun i => .var i.val)
  | .abstraction n => some (.lam {c with env := n :: c.env, sink := .port n 2})
  | .application f x => some (.app {c with sink := f} {c with sink := x})
  | .follow (.port n 0) => do
    let key ← keys n
    let some (.port _ slot) := mate g c.sink | none
    return .hop {c with branches := FanContext.push key (slot == 2) c.branches, sink := .port n 0}
  | .follow _ => none
  | .stuck => do
    let some (.port n 0) := mate g c.sink | none
    guard (label g n == some .dupPos)
    let key ← keys n
    let bit :: tail := c.branches key | none
    let rest := fun j => if j = key then tail else c.branches j
    return .hop ⟨c.env,rest,.port n (if bit then 2 else 1)⟩

def read [DecidableEq K] (g : Net Tag) (keys : Nat → Option K) : Nat → Cursor K → Option Term
  | 0,_ => none
  | k+1,c =>
    match visit g keys c with
    | none => none
    | some (.var i) => some (.var i)
    | some (.lam b) => (read g keys k b).map .lam
    | some (.app f x) => (read g keys k f).bind fun fn => (read g keys k x).map (.app fn)
    | some (.hop u) => read g keys k u

theorem read_mono [DecidableEq K] {keys : Nat → Option K} (ok : read g keys k c = some t) (le : k ≤ m) :
    read g keys m c = some t := by
  induction k generalizing c t m with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have bound := Nat.le_of_succ_le_succ le
    cases next : visit g keys c with
    | none => simp [read,next] at ok
    | some step =>
      cases step <;> simp only [read,next] at ok ⊢
      case var => exact ok
      case lam =>
        obtain ⟨b,h,rfl⟩ := Option.map_eq_some_iff.mp ok
        simp [ih h bound]
      case app =>
        obtain ⟨f,fn,tail⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨x,arg,rfl⟩ := Option.map_eq_some_iff.mp tail
        simp [ih fn bound,ih arg bound]
      case hop => exact ih ok bound

def atFuel (r : RefState) (k : Nat) : Option Term := do
  let book ← requests? r
  read r.net (keyAt book) k ⟨[],fun _ => [],.pin 0⟩

private theorem fuel_mono (ok : atFuel r k = some t) (le : k ≤ m) : atFuel r m = some t := by
  obtain ⟨book,ready,body⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨book,ready,read_mono body le⟩

/-- This observer is partial. In particular the syntax initializer for
    Lineage recognizes a binder fork with two direct variable leaves. -/
def observation : ReferenceObservation where
  denotes r v := ∃ k, atFuel r k = some v
  unique := by
    rintro r v w ⟨k,left⟩ ⟨m,right⟩
    exact Option.some.inj ((fuel_mono left (Nat.le_max_left k m)).symm.trans
      (fuel_mono right (Nat.le_max_right k m)))

open InterleavedErasureCollision (rowsEnd columnsEnd rowsNF columnsNF)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- The inputs have isomorphic erased terminal nets. The history identifies
    different negative fans as siblings of the positive fan. -/
theorem collision_keys :
    let lookup := fun r n => (requests? r).bind (fun book => keyAt book n)
    (lookup rowsEnd 34).isSome ∧ lookup rowsEnd 34 = lookup rowsEnd 43 ∧ lookup rowsEnd 34 ≠ lookup rowsEnd 37 ∧
    (lookup columnsEnd 44).isSome ∧ lookup columnsEnd 44 = lookup columnsEnd 34 ∧ lookup columnsEnd 44 ≠ lookup columnsEnd 40 := by
  decide +kernel

theorem collision_reads : observation.denotes rowsEnd rowsNF ∧ observation.denotes columnsEnd columnsNF :=
  ⟨⟨12,by decide +kernel⟩,⟨12,by decide +kernel⟩⟩

/-- In the two runs every visited fan's ordered uses resolve to its
    reconstructed lexical owner in the independently recovered input. -/
theorem collision_lexical :
    let check := fun (r : RefState) (nodes : List Nat) => (input? r).any fun I =>
      let book := Lineage.history I r.past
      nodes.all fun n => (keyAt book n).any fun q =>
        Source.binderAt I.source q.uses.first == some q.binder.origin &&
        Source.binderAt I.source q.uses.second == some q.binder.origin &&
        q.uses.first != q.uses.second
    check rowsEnd [34,37,43] ∧ check columnsEnd [44,34,40] := by decide +kernel

/-- For these two whole reference histories the observation denotes exactly
    the source beta normal forms. No source reduction is called by atFuel. -/
theorem collision_correct (v : Term) :
    (observation.denotes rowsEnd v ↔ InterleavedErasureCollision.rows.NormalFormOf v) ∧
    (observation.denotes columnsEnd v ↔ InterleavedErasureCollision.columns.NormalFormOf v) := by
  have one {s : Term} {r : RefState} {t : Term}
      (seen : observation.denotes r t) (nf : s.NormalFormOf t) :
      observation.denotes r v ↔ s.NormalFormOf v :=
    ⟨fun h => observation.unique seen h ▸ nf,fun h => nf.unique h ▸ seen⟩
  exact ⟨one collision_reads.1 InterleavedErasureCollision.sources.2.2.1,
    one collision_reads.2 InterleavedErasureCollision.sources.2.2.2⟩

end S8S10.PortOrigin.LineageRootObservation
