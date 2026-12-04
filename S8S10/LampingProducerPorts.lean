import S8S10.FrozenFanWindow
import S8S10.LampingCurrentSquare
import S8S10.LampingFamilyWindow
import S8S10.LexicalWireMarks
import S8S10.ProducerBindingTransport

namespace S8S10.PortOrigin.LampingProducerPorts

open Lamping
open Source (Addr binderAt subtermAt)
open Development (Mark Marked)
open SocketCausality (Tree)
open SourceMarkWords (address? code)
open LampingProjection (encode AccessBinds)

/-- The constraints from one auxiliary on a candidate lexical edge. The
    addresses belong to the successor, except for the parent of a copy. -/
inductive Port where
  | binder (atLam : Addr)
  | variable (atUse : Addr)
  | copies (oldUse : Addr)
  deriving DecidableEq, Repr

def variableAddress (s : Marked) (m : Mark) : Option Addr := do
  let p ← address? s (code m)
  let .var _ ← subtermAt s.erase p | none
  return p

def binderAddress (s : Marked) (m : Mark) : Option Addr := do
  let p ← address? s (code m)
  let .lam _ ← subtermAt s.erase p | none
  return p

private def bodyProducer (g : Net Tag) (neg : Tree) : Option Mark := do
  let .output a slot object _ := neg | none
  guard (a == actionOf .lam .dupNeg false)
  let (false,1,_) ← PropagatedSocket.frontLayout a slot | none
  let .object original ← DynamicBinderPorts.decode g object | none
  return original

/-- Follow a source variable at a lambda's body socket through two copies.
    Its mark can survive contraction of the intervening lambda. Both copy
    coordinates come from the producer patches. -/
def crossedBody (g : Net Tag) (u : Marked) (neg : Tree) (innerUse outerUse owner : Mark) : Option Addr := do
  let original ← bodyProducer g neg
  let body := {original with origin := original.origin ++ [.body]}
  let v ← variableAddress u (Lineage.inserted outerUse (Lineage.inserted innerUse body))
  let lam ← binderAddress u (Lineage.inserted outerUse owner)
  guard (binderAt u.erase v == some lam)
  return v

theorem crossedBody_binding (hit : crossedBody g u neg innerUse outerUse owner = some v) :
    ∃ b, binderAddress u (Lineage.inserted outerUse owner) = some b ∧ binderAt u.erase v = some b := by
  unfold crossedBody at hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨var,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b,found,rest⟩ := Option.bind_eq_some_iff.mp rest
  by_cases bound : binderAt u.erase var = some b
  · simp [bound,guard] at rest
    exact ⟨b,found,rest ▸ bound⟩
  · simp [bound,guard] at rest
    contradiction

/-- Read one positive auxiliary from the actual producer geometry. On a
    COMM output the crossed fork socket identifies the focused variable. -/
def positive (g : Net Tag) (u : Marked) (tree : Tree) (i : Bool) : Option Port := do
  match DynamicBinderPorts.decode g tree with
  | some (.front m q) => return .binder (← binderAddress u (Lineage.inserted (q.uses.get i) m))
  | _ =>
    let .output a slot pos neg := tree | none
    guard (a == actionOf .dupPos .dupNeg false)
    let (true,col,order) ← PropagatedSocket.frontLayout a slot | none
    guard (col < 2)
    let .front owner q ← DynamicBinderPorts.decode g pos | none
    let outerUse := q.uses.get (order.get i)
    match ← DynamicBinderPorts.decode g neg with
    | .fork f => return .variable (← variableAddress u (Lineage.inserted outerUse (f.uses.get (col == 1))))
    | .moving f => return .variable (← crossedBody g u neg (f.uses.get (col == 1)) outerUse owner)
    | _ => none

/-- A fork selects copies of one earlier lexical use. A moving front
    selects an actual child of the object, then follows its copied mark. -/
def negative (g : Net Tag) (s u : Marked) (tree : Tree) (j : Bool) : Option Port := do
  match ← DynamicBinderPorts.decode g tree with
  | .fork f => return .copies (← variableAddress s (f.uses.get j))
  | .moving q =>
    let .output a slot obj _ := tree | none
    let (false,aux,_) ← PropagatedSocket.frontLayout a slot | none
    let (m,dir) ← if a.positive == .lapp && aux < 2 then do
        pure (← FrozenFanContact.appMark g obj, if aux == 0 then Branch.arg else .fn)
      else if a.positive == .lam && aux == 1 then do
        let .object m ← DynamicBinderPorts.decode g obj | none
        pure (m,Branch.body)
      else none
    let root ← address? s (code m)
    let leaf ← RepeatedSource.markAt s (root ++ [dir])
    return .variable (← variableAddress u (Lineage.inserted (q.uses.get j) leaf))
  | _ => none

def Port.admits (s u : Marked) (v b : Addr) : Port → Bool
  | .binder p => b == p
  | .variable p => v == p
  | .copies p =>
    match SourceEventOrigins.read s u v with
    | some [_,leaf] => leaf == p
    | _ => false

/-- Missing producer information aborts the query. Two resolved ports
    can return a negative answer about a particular variable and binder. -/
def query (g : Net Tag) (s u : Marked) (pos neg : Tree) (i j : Bool) (v b : Addr) : Option Bool := do
  let left ← positive g u pos i
  let right ← negative g s u neg j
  return left.admits s u v b && right.admits s u v b && binderAt u.erase v == some b

theorem query_defined :
    (query g s u pos neg i j v b).isSome = true ↔
      (positive g u pos i).isSome = true ∧ (negative g s u neg j).isSome = true := by
  cases l : positive g u pos i <;> cases r : negative g s u neg j <;> simp [query,l,r]

/-- A single lexical observation suffices, including when a complete
    physical family has also rewritten syntax outside the observed region. -/
private theorem graph_answer {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    {net : Graph.Net AG.signature N B W} {root : B} (lexical : AccessBinds net root v b ↔ binderAt u.erase v = some b)
    (left : positive g u pos i = some l) (right : negative g s u neg j = some r) :
    query g s u pos neg i j v b = some bit ↔
      (bit = true ↔ l.admits s u v b = true ∧ r.admits s u v b = true ∧ AccessBinds net root v b) := by
  rw [lexical]
  by_cases bound : binderAt u.erase v = some b <;> cases bit <;>
    cases hl : l.admits s u v b <;> cases hr : r.admits s u v b <;>
    simp [query,left,right,hl,hr,bound]

/-- Recover the moving binder from the positive fan's birth, including a
    front propagated by an earlier COMM. Only its producing action is read. -/
def movingBinder (g : Net Tag) (pos : Tree) : Option Mark := do
  match DynamicBinderPorts.decode g pos with
  | some (.front _ q) => return q.owner
  | _ =>
    let .output a slot parent _ := pos | none
    guard (a == actionOf .dupPos .dupNeg false)
    let (true,_,_) ← PropagatedSocket.frontLayout a slot | none
    let .front _ q ← DynamicBinderPorts.decode g parent | none
    return q.owner

/-- Given a finite source snapshot, the moving binder must actually be the
    function of an enabled beta at this address. -/
def binderEvent (s : Marked) (m : Mark) : Option (Addr × Marked) := do
  let owner ← address? s (code m)
  let cut := owner.dropLast
  guard (owner == cut ++ [.fn])
  return (cut,← FiniteSourceHistory.step s cut)

def event (g : Net Tag) (s : Marked) (pos : Tree) : Option (Addr × Marked) :=
  (movingBinder g pos).bind (binderEvent s)

theorem event_at (legal : FiniteSourceHistory.Reach (FiniteSourceHistory.initial t) s)
    (named : movingBinder g pos = some m) (read : RepeatedSource.markAt s (p ++ [.fn]) = some m)
    (fire : FiniteSourceHistory.step s p = some u) : event g s pos = some (p,u) := by
  have addr := SourceMarkWords.address_of_read (SourceMarkWords.preserves legal (SourceMarkWords.initial_free _)) read
  simp [event,binderEvent,named,addr,fire,guard]

theorem binderEvent_source (hit : binderEvent s m = some (p,u)) :
    (RepeatedSource.markAt s (p ++ [.fn])).map code = some (code m) ∧ FiniteSourceHistory.step s p = some u := by
  obtain ⟨owner,addr,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨u',fire,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have h : owner = owner.dropLast ++ [.fn] := by
    by_cases same : owner = owner.dropLast ++ [.fn]
    · exact same
    · simp [guard,same] at ok
  have mark := List.find?_some (p := fun a => (RepeatedSource.markAt s a).map code == some (code m)) addr
  exact ⟨(congrArg (fun a => (RepeatedSource.markAt s a).map code) h).symm.trans (beq_iff_eq.mp mark),fire⟩

theorem event_source (hit : event g s pos = some (p,u)) :
    ∃ m, movingBinder g pos = some m ∧
      (RepeatedSource.markAt s (p ++ [.fn])).map code = some (code m) ∧ FiniteSourceHistory.step s p = some u := by
  obtain ⟨m,name,found⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨m,name,binderEvent_source found⟩

/-- The two historical names and the event are checked before testing
    any candidate lexical edge. -/
def observe (r : RefState) (p n : Nat) (s : Marked) (i j : Bool) (v b : Addr) : Option Bool := do
  let pos ← SocketCausality.atNode r p .dupPos
  let neg ← SocketCausality.atNode r n .dupNeg
  let (_,u) ← event r.initialNet s pos
  query r.initialNet s u pos neg i j v b

theorem observe_graph {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    {net : Graph.Net AG.signature N B W} {root : B} (lexical : AccessBinds net root v b ↔ binderAt u.erase v = some b)
    (px : SocketCausality.atNode r p .dupPos = some x) (ny : SocketCausality.atNode r n .dupNeg = some y)
    (cut : event r.initialNet s x = some (atCut,u)) :
    observe r p n s i j v b = some bit ↔
      ∃ l h, positive r.initialNet u x i = some l ∧ negative r.initialNet s u y j = some h ∧
        (bit = true ↔ l.admits s u v b = true ∧ h.admits s u v b = true ∧ AccessBinds net root v b) := by
  simp only [observe,px,ny,cut,Option.bind_eq_bind,Option.bind_some]
  cases left : positive r.initialNet u x i with
  | none => simp [query,left]
  | some l =>
    cases right : negative r.initialNet s u y j with
    | none => simp [query,left,right]
    | some h => simpa using graph_answer (bit := bit) lexical left right

/-- The producer supplies the current beta. For an isolated query region,
    replay its entire computed family and check positives and negatives
    on the actual graph. The candidate owner may lie outside the region. -/
theorem observe_family (ct : t.Closed) (past : Lambda.ParallelHistory (encode t) (encode s.erase))
    (complete : Lambda.CompleteDerivation past)
    (ran : FiniteSourceHistory.run (FiniteSourceHistory.initial t) (past.derivation.paths.map LampingProjection.address) = some s)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (px : SocketCausality.atNode r p .dupPos = some x) (ny : SocketCausality.atNode r n .dupNeg = some y)
    (located : event (compileRoot A t) s x = some (cut,u)) :
    ∃ members before after_, LampingProjection.familyAt (encode t) past.derivation.paths
        (cut.map LampingProjection.direction) = some members ∧
      LampingProjection.FamilyAccess (encode t) (encode s.erase) (Lambda.Marked.mark members (encode s.erase)).dev.erase
        members before after_ ∧
      ∀ {region}, LampingFamilyWindow.Isolated members region cut → ∀ i j inside b bit,
        observe r p n s i j (region ++ inside) b = some bit ↔
          ∃ l h, positive r.initialNet u x i = some l ∧ negative r.initialNet s u y j = some h ∧
            (bit = true ↔ l.admits s u (region ++ inside) b = true ∧ h.admits s u (region ++ inside) b = true ∧
              AccessBinds after_.net (.inl ()) (region ++ inside) b) := by
  obtain ⟨_,_,_,fire⟩ := event_source located
  have beta := LampingProjection.beta_at fire
  obtain ⟨members,b,a,found,stage,localReads⟩ := LampingFamilyWindow.realize ct past complete ran ⟨_,beta.redex⟩
  refine ⟨members,b,a,found,stage,?_⟩
  intro region apart
  obtain ⟨_,_,_,_,_,_,_,reads⟩ := localReads apart fire
  exact fun _ _ inside owner _ => observe_graph (reads inside owner) px ny (RefState.initialNet_of_steps pre ▸ located)

private def edges (s u : Marked) (left right : Port) :=
  (FiniteSourceHistory.addresses u).filterMap fun v => do
    let b ← binderAt u.erase v
    guard (left.admits s u v b && right.admits s u v b)
    return (v,b)

private theorem mem_edges : (v,b) ∈ edges s u l h ↔
    l.admits s u v b = true ∧ h.admits s u v b = true ∧ binderAt u.erase v = some b := by
  constructor
  · intro mem
    obtain ⟨v',_,found⟩ := List.mem_filterMap.mp mem
    obtain ⟨b',bound,ok⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,adm,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    by_cases pass : (l.admits s u v b && h.admits s u v b) = true
    · exact ⟨(Bool.and_eq_true_iff.mp pass).1,(Bool.and_eq_true_iff.mp pass).2,bound⟩
    · simp [guard,pass] at adm
  · rintro ⟨left,right,bound⟩
    obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total u bound).1
    exact List.mem_filterMap.mpr ⟨v,SourceMarkWords.address_mem read,by simp [bound,left,right,guard]⟩

/-- Enumerate both endpoints for each port combination. A resolved cell
    with no lexical edge is returned as an empty list. -/
def table (r : RefState) (p n : Nat) (s : Marked) (i j : Bool) : Option (List (Addr × Addr)) := do
  let pos ← SocketCausality.atNode r p .dupPos
  let neg ← SocketCausality.atNode r n .dupNeg
  let (_,u) ← event r.initialNet s pos
  return edges s u (← positive r.initialNet u pos i) (← negative r.initialNet s u neg j)

theorem same_table (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (other : Schedule.Steps (RefStep o') h (refInit A t) r')
    (same : ProducerBindingTransport.Same r p n r' p' n') :
    table r p n = table r' p' n' := by
  obtain ⟨name,first,second⟩ := same
  obtain ⟨px,ny⟩ := ProducerBindingTransport.key_iff.mp first
  obtain ⟨px',ny'⟩ := ProducerBindingTransport.key_iff.mp second
  funext s i j
  simp only [table,px,ny,px',ny',RefState.initialNet_of_steps pre,RefState.initialNet_of_steps other]

theorem table_entry : (∃ ws, table r p n s i j = some ws ∧ (v,b) ∈ ws) ↔
    observe r p n s i j v b = some true := by
  unfold table observe query
  cases SocketCausality.atNode r p .dupPos <;> simp
  rename_i x
  cases SocketCausality.atNode r n .dupNeg <;> simp
  rename_i y
  cases event r.initialNet s x <;> simp
  rename_i cut
  cases positive r.initialNet cut.2 x i <;> simp
  cases negative r.initialNet s cut.2 y j <;> simp [mem_edges,and_assoc]

theorem table_binding : BindingChoice.binding (table r p n s) i j ↔
    ∃ v b, observe r p n s i j v b = some true := by
  simp only [← table_entry]
  cases hit : table r p n s i j with
  | none => simp [BindingChoice.binding,hit]
  | some ws =>
    cases ws with
    | nil => simp [BindingChoice.binding,hit]
    | cons hd rest =>
      obtain ⟨v,b⟩ := hd
      simp only [BindingChoice.binding,hit]
      exact ⟨fun _ => ⟨v,b,_,rfl,.head _⟩,fun _ => rfl⟩

/-- Keep the actual projected history when two generations have identical
    unlabelled syntax. Projection equivalence is relative to the original input. -/
inductive Replay : {src dst : Lambda.Term} → Lambda.ParallelHistory src dst →
    AG.ActualNet (AG.Boundary src) → Prop where
  | projected {original current : Lambda.Labelled.LTerm} {schemas : List AG.Schema}
      {g : AG.ActualNet (AG.Boundary original.erase)} {raw requested : Lambda.ParallelHistory original.erase current.erase}
      (seed : Lambda.Labelled.INIT original)
      (trace : AG.LabelledGraphProjection (AG.ActualNet.initial original.erase) g (.inl ()) schemas original current raw)
      (order : Lambda.PermEq raw requested) : Replay requested g

theorem replay (closed : Lambda.Closed src) {past : Lambda.ParallelHistory src dst}
    (whole : Lambda.CompleteDerivation past) :
    ∃ graph, Replay past graph ∧ AG.Matches graph.net (.inl ()) dst := by
  suffices seeded : ∀ original : Lambda.Labelled.LTerm, original.erase = src → Lambda.Labelled.INIT original →
      ∃ graph, Replay past graph ∧ AG.Matches graph.net (.inl ()) dst from
    seeded _ (Lambda.Labelled.erase_initLabels _) (Lambda.Labelled.init_is_INIT _)
  intro original eq seed
  subst src
  obtain ⟨target,current,schemas,raw,endpoint,trace,perm,domain⟩ :=
    AG.ExposureScheduling.finiteGivenFamilyReplay (AG.Readback.ExecutableNet.initial _) rfl seed closed
      (LampingProjection.initial_domain closed) whole
  subst dst
  exact ⟨target.graph,.projected seed trace perm,domain.matching⟩

end S8S10.PortOrigin.LampingProducerPorts
