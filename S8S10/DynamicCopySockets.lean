import S8S10.LampingCoincidentEvents
import S8S10.LampingMarkedPortSpec

namespace S8S10.PortOrigin.DynamicCopySockets

open Lamping
open Development (Mark Marked)
open Source (Addr)
open SocketCausality (Tree)
open DynamicBinderPorts (Fork Label)
open SourceMarkWords (code address?)
open ProducerBindingTransport (Key key)
open FiniteSourceHistory (initial run)
open LampingProjection (encode address)
open LampingSourceTableReader (markings)

private def ofLabel : Label → Option Fork
  | .fork q | .moving q | .front _ q => some q
  | _ => none

def reorder (q : Fork) (order : Branches Bool) : Fork :=
  {q with uses := ⟨q.uses.get order.first,q.uses.get order.second⟩}

/-- A propagated fan inherits the mover's branch order from its RHS. A copied
    original fork instead carries the mark of the substitution that copied it. -/
def request (g : Net Tag) : Tree → Option Fork
  | .input v => (DynamicBinderPorts.decode g (.input v)).bind ofLabel
  | .output a k x y =>
    match PropagatedSocket.frontLayout a k with
    | some (true,_,bs) => (request g x).map (reorder · bs)
    | some (false,_,bs) => (request g y).map (reorder · bs)
    | none => (DynamicBinderPorts.decode g (.output a k x y)).bind ofLabel

/-- Trace an APP or LAPP copy back to its compiler occurrence. Only the
    native copy output selects the substitution use at each generation. -/
def application (g : Net Tag) : Tree → Option Mark
  | .input (.application a) => some ⟨a,[]⟩
  | .input _ => none
  | .output a slot x y => do
    let left := a == actionOf .dupPos .app false
    guard (left || a == actionOf .lapp .dupNeg false)
    let rhs ← nativeRhs false a.positive a.negative
    let .copy i ← GroupedRequestOrigins.route rhs left (if left then .app else .lapp) slot | none
    let q ← if left then request g x else request g y
    let m ← if left then application g y else application g x
    return Lineage.inserted (q.uses.get i) m

structure Pin where
  caller : Mark
  use : Mark
  object : Mark
  child : Addr
  deriving DecidableEq, Repr

def focus (g : Net Tag) (obj : Tree) (tag : Tag) (aux : Nat) : Option (Mark × Addr) := do
  match tag,aux with
  | .app,0 | .lapp,0 => return (← application g obj,[.arg])
  | .app,1 => return (← application g obj,[])
  | .lapp,1 => return (← application g obj,[.fn])
  | .lam,1 =>
    let .object m ← DynamicBinderPorts.decode g obj | none
    return (m,[.body])
  | .dupNeg,0 | .dupNeg,1 =>
    let .fork q ← DynamicBinderPorts.decode g obj | none
    return (q.uses.get (aux == 1),[])
  | _,_ => none

def pin (g : Net Tag) (tree : Tree) (side : Bool) : Option Pin := do
  let .output a k x y := tree | none
  let (left,aux,bs) ← PropagatedSocket.frontLayout a k
  let q ← request g (if left then x else y)
  let (m,child) ← focus g (if left then y else x) (if left then a.negative else a.positive) aux
  return ⟨q.owner,q.uses.get (bs.get side),m,child⟩

/-- Both locations refer to this source beta. The actual copied subtree must
    decode back to these two parents in the predecessor before it admits any
    variable in its scope. -/
def Pin.resolve (d : Pin) (s u : Marked) (cut : Addr) : Option Addr := do
  guard (address? s (code d.caller) == some (cut ++ [.fn]))
  let use ← address? s (code d.use)
  guard (Source.binderAt s.erase use == some (cut ++ [.fn]))
  let base ← address? s (code d.object)
  let obj := base ++ d.child
  guard ((cut ++ [Branch.arg]).isPrefixOf obj)
  let m ← RepeatedSource.markAt s obj
  let q ← address? u (code (Lineage.inserted d.use m))
  guard (SourceEventOrigins.read s u q == some [use,obj])
  return q

def root (g : Net Tag) (s u : Marked) (cut : Addr) (tree : Tree) (i : Bool) :=
  (pin g tree i).bind (fun d => d.resolve s u cut)

/-- Locate the fired binder using the physical positive fan's producer.
    Each pin separately checks its caller and both substitution parents. -/
def event (g : Net Tag) (s : Marked) (x : Tree) := do
  let q ← request g x
  LampingProducerPorts.binderEvent s q.owner

def cells (g : Net Tag) (pair : Key) (s u : Marked) (cut : Addr) (i j : Bool) := do
  let left ← root g s u cut pair.1 i
  let right ← root g s u cut pair.2 j
  return LampingJoinedPorts.boundRows u.erase (fun v _ => left.isPrefixOf v && right.isPrefixOf v)

/-- Independently choose a finite source history, interpret the native
    producers there, and retain only complete four-port observations. -/
def reader : SourceTableSemantics.Reader := fun t r p n moves rows =>
  ∃ pair pre s cut u, key r p n = some pair ∧ run (initial t) pre = some s ∧
    event r.initialNet s pair.1 = some (cut,u) ∧ moves = pre ++ [cut] ∧
    (∃ h : Lambda.ParallelHistory (encode t) (encode u.erase),
      Lambda.CompleteDerivation h ∧ h.derivation.paths.map address = moves) ∧
    (∀ i j, (cells r.initialNet pair s u cut i j).isSome = true) ∧
    rows = markings u (cells r.initialNet pair s u cut)

theorem table_iff (left : root g s u cut pair.1 i = some a)
    (right : root g s u cut pair.2 j = some z) :
    LampingMarkedWireCheck.Entry (cells g pair s u cut) i j (v,b) ↔
      Source.binderAt u.erase v = some b ∧ a.isPrefixOf v = true ∧ z.isPrefixOf v = true := by
  simp [LampingMarkedWireCheck.Entry,cells,left,right,LampingJoinedPorts.mem_boundRows]

theorem event_step (hit : event g s x = some (c,u)) : FiniteSourceHistory.step s c = some u := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  exact (LampingProducerPorts.binderEvent_source hit).2

theorem checked {t : Term} (ct : t.Closed) (read : reader t r p n ps rows) :
    LampingMarkedWireCheck.Checked t ps rows := by
  obtain ⟨pair,prior,s,cut,u,_,ran,fire,rfl,⟨h,whole,_⟩,_,rfl⟩ := read
  obtain ⟨graph,real,matching⟩ := LampingProducerPorts.replay ((LampingProjection.index_scoped t 0).mpr ct) whole
  have reach := (LampingMarkedWireCheck.replay_domain ((LampingProjection.index_scoped t 0).mpr ct) real).1
  apply LampingMarkedWireCheck.of_rows (s := u) (by simp [FiniteSourceHistory.run_append,ran,run,event_step fire]) _ reach matching
  rintro i j v b ⟨ws,cell,mem⟩
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp cell
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have bind := (LampingJoinedPorts.mem_boundRows.mp mem).1
  exact ⟨bind,bind⟩

theorem same_tables (l : Schedule.Steps (RefStep o) k (refInit A t) r)
    (h : Schedule.Steps (RefStep q) m (refInit A t) z)
    (same : ProducerBindingTransport.Same r p n z p' n') : reader t r p n = reader t z p' n' := by
  obtain ⟨pair,a,b⟩ := same
  funext ps rows
  simp only [reader,a,b,RefState.initialNet_of_steps l,RefState.initialNet_of_steps h]

/-- A source substitution that has the asserted marks at the indicated
    positions resolves the physical pin, without comparing request identities. -/
theorem resolve_of_marks {d : Pin} (before : FiniteSourceHistory.Reach (initial t) s)
    (after_ : FiniteSourceHistory.Reach (initial t) u)
    (caller : RepeatedSource.markAt s (cut ++ [.fn]) = some d.caller)
    (use : RepeatedSource.markAt s v = some d.use) (bound : Source.binderAt s.erase v = some (cut ++ [.fn]))
    (base : RepeatedSource.markAt s a = some d.object)
    (part : (cut ++ [Branch.arg]).isPrefixOf (a ++ d.child) = true)
    (obj : RepeatedSource.markAt s (a ++ d.child) = some m)
    (newborn : RepeatedSource.markAt u z = some (Lineage.inserted d.use m)) :
    d.resolve s u cut = some z := by
  have free := SourceMarkWords.preserves before (SourceMarkWords.initial_free _)
  have free' := SourceMarkWords.preserves after_ (SourceMarkWords.initial_free _)
  have parents : SourceEventOrigins.read s u z = some [v,a ++ d.child] := by
    simp only [SourceEventOrigins.read,newborn,Option.bind_some]
    exact SourceMarkWords.inserted_origins before use obj
  simp only [List.isPrefixOf_iff_prefix] at part
  simp [Pin.resolve,SourceMarkWords.address_of_read free caller,SourceMarkWords.address_of_read free use,
    bound,SourceMarkWords.address_of_read free base,part,obj,SourceMarkWords.address_of_read free' newborn,parents,guard]

/-- A physical Lamping realization answers *both* successful and unsuccessful
    lexical queries in each resolved native cell. The port restriction is kept
    separate from the graph's ownership test. -/
theorem graph_table {t : Term} {u : Marked} (ct : t.Closed) {h : Lambda.ParallelHistory (encode t) (encode u.erase)}
    {graph : AG.ActualNet (AG.Boundary (encode t))}
    (replay : LampingProducerPorts.Replay h graph)
    (left : root g s u cut pair.1 i = some a) (right : root g s u cut pair.2 j = some z) :
    LampingMarkedWireCheck.Entry (cells g pair s u cut) i j (v,b) ↔
      LampingProjection.AccessBinds graph.net (.inl ()) v b ∧ a.isPrefixOf v = true ∧ z.isPrefixOf v = true := by
  rw [table_iff left right,LampingProjection.accessBinds_iff _ _
    (LampingMarkedWireCheck.replay_domain ((LampingProjection.index_scoped t 0).mpr ct) replay).2]

private theorem mapped {f : α → Option β} {xs : List α} (ok : ∀ a ∈ xs, (f a).isSome = true) :
    ∃ ms, xs.mapM f = some ms ∧ ∀ b, b ∈ ms ↔ ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨m,head⟩ := Option.isSome_iff_exists.mp (ok x (.head _))
    obtain ⟨ms,rest,all⟩ := ih fun a mem => ok a (.tail _ mem)
    refine ⟨m::ms,by simp [List.mapM_cons,head,rest],?_⟩
    intro b
    simp only [List.mem_cons,all]
    constructor
    · rintro (rfl | ⟨a,mem,found⟩)
      · exact ⟨x,.inl rfl,head⟩
      · exact ⟨a,.inr mem,found⟩
    · rintro ⟨a,(rfl | mem),found⟩
      · exact .inl (Option.some.inj (found.symm.trans head))
      · exact .inr ⟨a,mem,found⟩

/-- Marking a list of lexical bindings preserves and reflects membership.
    The test may encode any restriction derived from the native auxiliaries. -/
theorem marked_bound_rows {xs : LampingContactReadings.Table} {u : Marked} {test : Addr → Addr → Bool}
    (row : xs i j = some (LampingJoinedPorts.boundRows u.erase test)) :
    LampingMarkedWireCheck.Entry (markings u xs) i j w ↔
    ∃ v b, LampingSourceTableReader.markedPair u (v,b) = some w ∧
      Source.binderAt u.erase v = some b ∧ test v b = true := by
  obtain ⟨ms,hit,mem⟩ := mapped (xs := LampingJoinedPorts.boundRows u.erase test)
    (f := LampingSourceTableReader.markedPair u) (by
    rintro ⟨v,b⟩ h
    obtain ⟨v',b'⟩ := LexicalWireMarks.total u (LampingJoinedPorts.mem_boundRows.mp h).1
    obtain ⟨_,atV⟩ := Option.isSome_iff_exists.mp v'
    obtain ⟨_,atB⟩ := Option.isSome_iff_exists.mp b'
    simp [LampingSourceTableReader.markedPair,atV,atB])
  have marked : markings u xs i j = some ms := by simp [markings,row,hit]
  simp only [LampingMarkedWireCheck.Entry,marked,Option.some.injEq,exists_eq_left']
  constructor
  · intro inside
    obtain ⟨⟨v,b⟩,incl,lit⟩ := (mem w).mp inside
    exact ⟨v,b,lit,LampingJoinedPorts.mem_boundRows.mp incl⟩
  · rintro ⟨v,b,lit,yes⟩
    exact (mem w).mpr ⟨_,LampingJoinedPorts.mem_boundRows.mpr yes,lit⟩

private theorem marked_iff {g : Net Tag} (left : root g s u cut pair.1 i = some a)
    (right : root g s u cut pair.2 j = some z) :
    LampingMarkedWireCheck.Entry (markings u (cells g pair s u cut)) i j w ↔
    ∃ v b, LampingSourceTableReader.markedPair u (v,b) = some w ∧
      Source.binderAt u.erase v = some b ∧ a.isPrefixOf v = true ∧ z.isPrefixOf v = true := by
  have row : cells g pair s u cut i j = some (LampingJoinedPorts.boundRows u.erase
      (fun v _ => a.isPrefixOf v && z.isPrefixOf v)) := by unfold cells; rw [left,right]; rfl
  simpa only [Bool.and_eq_true] using (marked_bound_rows (w := w) row)

/-- A complete four-port test for *each* report of this reader, on *every*
    graph realizing its source history. The copy roots for the row and column
    are recovered independently of the proposed lexical binding. -/
theorem report_graph {t : Term} (ct : t.Closed) (read : reader t r p n ps rows) :
    ∃ pair prior s cut u, key r p n = some pair ∧ run (initial t) prior = some s ∧
      event r.initialNet s pair.1 = some (cut,u) ∧ run (initial t) ps = some u ∧
      ∃ h : Lambda.ParallelHistory (encode t) (encode u.erase), h.derivation.paths.map address = ps ∧
      (∃ graph, LampingProducerPorts.Replay h graph) ∧ ∀ graph, LampingProducerPorts.Replay h graph →
      ∀ i j, ∃ a z, root r.initialNet s u cut pair.1 i = some a ∧ root r.initialNet s u cut pair.2 j = some z ∧
        ∀ w, LampingMarkedWireCheck.Entry rows i j w ↔ ∃ v b, LampingSourceTableReader.markedPair u (v,b) = some w ∧
          LampingProjection.AccessBinds graph.net (.inl ()) v b ∧ a.isPrefixOf v = true ∧ z.isPrefixOf v = true := by
  obtain ⟨pair,prior,s,cut,u,name,ran,fire,rfl,⟨h,whole,script⟩,defined,rfl⟩ := read
  have cl := (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨graph,real,_⟩ := LampingProducerPorts.replay cl whole
  refine ⟨pair,prior,s,cut,u,name,ran,fire,by simp [FiniteSourceHistory.run_append,ran,run,event_step fire],
    h,script,⟨graph,real⟩,fun other replay i j => ?_⟩
  obtain ⟨_,cell⟩ := Option.isSome_iff_exists.mp (defined i j)
  obtain ⟨a,left,rest⟩ := Option.bind_eq_some_iff.mp cell
  obtain ⟨z,right,_⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨a,z,left,right,fun w => ?_⟩
  simp only [marked_iff left right,LampingProjection.accessBinds_iff _ _
    (LampingMarkedWireCheck.replay_domain cl replay).2]

end S8S10.PortOrigin.DynamicCopySockets
