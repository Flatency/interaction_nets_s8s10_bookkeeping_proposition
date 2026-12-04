import S8S10.DynamicCopySockets

namespace S8S10.PortOrigin.SubdividedSourcePorts

open Lamping
open Source (Addr)
open Development (Mark Marked)
open SocketCausality (Tree groups)
open FiniteSourceHistory (initial step)
open LampingSourceTableReader (markedPair markings)
open LampingProjection (encode)
open ProducerBindingTransport (Key key)

/-- A compiler fork names groups of original variable uses. -/
structure Fork where
  owner : Addr
  sides : Branches (List Addr)
  deriving DecidableEq

def original (g : Net Tag) (tree : Tree) : Option Fork := do
  let .input (.fork owner _) := tree | none
  return ⟨owner,⟨← groups g tree false,← groups g tree true⟩⟩

/-- Inspect a copy output using the native RHS wires, so its branch is
    determined by the port attached to its principal. -/
def copySide (action : Action) (slot : Nat) (left : Bool) (object : Tag) : Option Bool := do
  let rhs ← nativeRhs (action.pairing.getD false) action.positive action.negative
  let .copy i ← GroupedRequestOrigins.route rhs left object slot | none
  return i

/-- Rows identify lambda copies; columns identify variables within the
    segment actually inherited by the residual fork. Addresses in these
    lists belong to the *source before* the selected beta. -/
structure Scope where
  cut : Addr
  object : Addr
  rows : Branches (List Addr)
  inherited : List Addr
  columns : Branches (List Addr)
  deriving DecidableEq

private abbrev lamCopy := actionOf .lam .dupNeg false
private abbrev crossed := actionOf .dupPos .dupNeg false

/-- Travel from a cloned negative auxiliary through its new positive fan
    to the external auxiliary of the old negative fan. -/
def column (slot : Nat) (copiedSide j : Bool) : Option Bool := do
  let rhs ← nativeRhs false .dupPos .dupNeg
  let .port front atSide ← Readback.mate rhs (.port slot (1+j.toNat)) | none
  guard (atSide == 1+copiedSide.toNat)
  let .pin old ← Readback.mate rhs (.port front 0) | none
  guard (old == 2 || old == 3)
  return old == 3

/-- On the positive side, a lambda from one parent branch has been copied
    by that branch's child fork. On the negative side the old inner fork
    was copied at a COMM with the parent lambda front. The old branch,
    its complete partition and the source binder must agree. The choice
    at the contact being examined is never consulted. -/
def locate (g : Net Tag) (pair : Key) : Option Scope := do
  let .output a slot (.output base k (.input (.lambda lam)) parent) child := pair.1 | none
  let .output c s (.output b l (.input (.lambda otherLam)) otherParent) inner := pair.2 | none
  guard (a == lamCopy && base == lamCopy && b == lamCopy && c == crossed && lam == otherLam && parent == otherParent)
  let (false,0,rowOrder) ← PropagatedSocket.frontLayout a slot | none
  let (false,0,parentOrder) ← PropagatedSocket.frontLayout b l | none
  let branch ← copySide base k false .lam
  let inheritedSide ← copySide c s true .dupNeg
  guard (parentOrder.get inheritedSide == branch)
  let top ← original g parent
  let part ← original g child
  let vars ← original g inner
  let whole := top.sides.get branch
  guard (top.owner == part.owner && part.sides.first ++ part.sides.second == whole && vars.owner == lam)
  let cut := top.owner.dropLast
  guard (top.owner == cut ++ [.fn] && lam == cut ++ [.arg])
  return ⟨cut,lam,⟨part.sides.get rowOrder.first,part.sides.get rowOrder.second⟩,whole,
    ⟨vars.sides.get (← column s inheritedSide false),vars.sides.get (← column s inheritedSide true)⟩⟩

def inserted (use obj : Addr) : Mark := Lineage.inserted ⟨use,[]⟩ ⟨obj,[]⟩

def Scope.binders (w : Scope) (i : Bool) := (w.rows.get i).map (fun use => inserted use w.object)
def Scope.variables (w : Scope) (j : Bool) := w.inherited.flatMap (fun use =>
  (w.columns.get j).map (fun leaf => inserted use leaf))

def Scope.keep (w : Scope) (u : Marked) (i j : Bool) (v b : Addr) : Bool :=
  (markedPair u (v,b)).any fun (mv,mb) => (w.variables j).contains mv && (w.binders i).contains mb

def Scope.raw (w : Scope) (u : Marked) : LampingContactReadings.Table :=
  fun i j => some (LampingJoinedPorts.boundRows u.erase (w.keep u i j))

def Scope.table (w : Scope) (u : Marked) := markings u (w.raw u)

theorem Scope.graph_entry {t : Term} (w : Scope) {u : Marked} {g : AG.ActualNet (AG.Boundary (encode t))}
    (matchTerm : AG.Matches g.net (.inl ()) (encode u.erase)) :
    LampingMarkedWireCheck.Entry (w.table u) i j (mv,mb) ↔
      mv ∈ w.variables j ∧ mb ∈ w.binders i ∧ ∃ v b, markedPair u (v,b) = some (mv,mb) ∧
        LampingProjection.AccessBinds g.net (.inl ()) v b := by
  have row : w.raw u i j = some (LampingJoinedPorts.boundRows u.erase (w.keep u i j)) := rfl
  rw [Scope.table,DynamicCopySockets.marked_bound_rows row]
  simp only [LampingProjection.accessBinds_iff _ _ matchTerm]
  constructor
  · rintro ⟨v,b,atWire,bind,keep⟩
    simp [Scope.keep,atWire] at keep
    exact ⟨keep.1,keep.2,v,b,atWire,bind⟩
  · rintro ⟨use,owner,v,b,atWire,bind⟩
    exact ⟨v,b,atWire,bind,by simp [Scope.keep,atWire,use,owner]⟩

def report (t : Term) (g : Net Tag) (k : Key) := do
  let w ← locate g k
  let u ← step (initial t) w.cut
  return ([w.cut],w.table u)

def reader : SourceTableSemantics.Reader := fun t r p n ps rows =>
  ∃ k, key r p n = some k ∧ report t r.initialNet k = some (ps,rows)

theorem same_tables (left : Schedule.Steps (RefStep o) k (refInit A t) r)
    (right : Schedule.Steps (RefStep q) m (refInit A t) z) (same : ProducerBindingTransport.Same r p n z a b) :
    reader t r p n = reader t z a b := by
  obtain ⟨key_,x,y⟩ := same
  funext ps out
  simp only [reader,x,y,RefState.initialNet_of_steps left,RefState.initialNet_of_steps right]

theorem report_graph {t : Term} (ct : t.Closed) (h : reader t r p n ps out) :
    ∃ k w u, key r p n = some k ∧ locate r.initialNet k = some w ∧ step (initial t) w.cut = some u ∧
      ps = [w.cut] ∧
      (∃ g : AG.ActualNet (AG.Boundary (encode t)), AG.GraphReachable (AG.ActualNet.initial (encode t)) g ∧
        AG.Matches g.net (.inl ()) (encode u.erase)) ∧
      ∀ g : AG.ActualNet (AG.Boundary (encode t)), AG.Matches g.net (.inl ()) (encode u.erase) →
        ∀ i j mv mb, LampingMarkedWireCheck.Entry out i j (mv,mb) ↔
          mv ∈ w.variables j ∧ mb ∈ w.binders i ∧ ∃ v b, markedPair u (v,b) = some (mv,mb) ∧
            LampingProjection.AccessBinds g.net (.inl ()) v b := by
  obtain ⟨k,id_,rep⟩ := h
  obtain ⟨w,hit,rep⟩ := Option.bind_eq_some_iff.mp rep
  obtain ⟨u,fire,rep⟩ := Option.bind_eq_some_iff.mp rep
  cases Option.some.inj rep
  obtain ⟨g,fs,_,tr,matching⟩ := LampingProjection.realize_first ct fire
  exact ⟨k,w,u,id_,hit,fire,rfl,⟨g,⟨fs,tr⟩,matching⟩,fun _ hyp _ _ _ _ => w.graph_entry hyp⟩

theorem checked {t : Term} (ct : t.Closed) (read : reader t r p n ps out) : LampingMarkedWireCheck.Checked t ps out := by
  obtain ⟨k,_,rep⟩ := read
  obtain ⟨w,_,rep⟩ := Option.bind_eq_some_iff.mp rep
  obtain ⟨u,fire,rep⟩ := Option.bind_eq_some_iff.mp rep
  cases Option.some.inj rep
  obtain ⟨g,fs,_,tr,matched⟩ := LampingProjection.realize_first ct fire
  apply LampingMarkedWireCheck.of_rows (s := u) (by simp [FiniteSourceHistory.run,fire]) (w.raw u) ⟨fs,tr⟩ matched
  rintro i j v b ⟨ws,eq,mem⟩
  cases Option.some.inj eq
  have bound := (LampingJoinedPorts.mem_boundRows.mp mem).1
  exact ⟨bound,bound⟩

end S8S10.PortOrigin.SubdividedSourcePorts
