import S8S10.LampingRootFanSite
import S8S10.LampingBindingCursor

namespace S8S10.PortOrigin.LampingRootFanBindings

open Lamping Graph AG Readback Readback.OccurrenceData
open LampingProjection (encode)
open LampingRootFanSite (Site)
open LampingBindingCursor (LexicalLoop between)
open Source (Addr)

variable {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
variable {g : Graph.Net signature N B W} {root : B}

/-- A witnessed row records the variable, its lexical owner, and a passage
    of their actual binding loop through the selected fan principals. -/
def Witness (s : Site g) (root : B) (x y : Bool) (v owner : Addr) : Prop :=
  ∃ edges, LexicalLoop g root v owner edges ∧ s.Visits x y edges

theorem supported {s : Site g} (h : Witness s root x y v owner) :
    Patch.supports (decide ((g.label s.left.val).index = (g.label s.right.val).index)) x y = true := by
  obtain ⟨edges,⟨_,_,_,b,c,loop,_⟩,visit⟩ := h
  exact s.support ⟨b,c,loop.proper⟩ visit

private def decode : Lambda.Term → Term
  | .var k => .var k
  | .app f a => .app (decode f) (decode a)
  | .lam b => .lam (decode b)

private theorem decode_encode (t : Term) : decode (encode t) = t := by
  induction t <;> simp_all [decode,LampingProjection.encode]

variable [DecidableEq N] [DecidableEq B] [DecidableEq W]

private def ports (k : Kind) : DecidableEq (signature.Port k) := by
  cases k with
  | garbage => exact inferInstanceAs (DecidableEq Unit)
  | op f => exact inferInstanceAs (DecidableEq (Unit ⊕ Aux f))

private def nodeEq (g : Graph.Net signature N B W) :
    DecidableEq (NodePort signature N g.label) := fun ⟨n,p⟩ ⟨m,q⟩ => by
  by_cases same : n = m
  · subst m
    letI := ports (g.label n).sort
    exact decidable_of_iff (p = q) ⟨fun h => h ▸ rfl,fun h => eq_of_heq (Sigma.mk.inj h).2⟩
  · exact .isFalse (fun h => same (Sigma.mk.inj h).1)

private instance : DecidableEq (AG.Endpoint g) := by
  letI := nodeEq g
  exact inferInstanceAs (DecidableEq (NodePort signature N g.label ⊕ (B ⊕ (W × Bool))))

private def infixAt [DecidableEq α] (needle : List α) : List α → Bool
  | [] => needle.isEmpty
  | a :: tail => needle.isPrefixOf (a :: tail) || infixAt needle tail

private theorem infixAt_iff [DecidableEq α] (needle hay : List α) :
    infixAt needle hay = true ↔ needle <:+: hay := by
  induction hay with
  | nil => simp [infixAt,List.infix_nil]
  | cons a tail ih => simp [infixAt,List.infix_cons_iff,List.isPrefixOf_iff_prefix,ih]

private def visits (s : Site g) (x y : Bool) (es : List (AG.Endpoint g)) :=
  infixAt (s.segments x y) es || infixAt (s.flip.segments y x) es

/-- The only inputs are the readback tree and the physical fan pair. Binding
    addresses and both endpoint paths are read from the tree itself. -/
def cell (tree : Tree g) (s : Site g) (x y : Bool) : List (Addr × Addr) :=
  let term := decode tree.erase
  (FiniteSourceHistory.addresses (FiniteSourceHistory.initial term)).filterMap fun v => do
    let owner ← Source.binderAt term v
    let edges ← between tree v owner
    guard (visits s x y edges)
    return (v,owner)

theorem mem_cell (domain : ReadbackDomain g root) (matching : Matches g root (encode t)) :
    (v,owner) ∈ cell (readbackTree domain) s x y ↔ Witness s root x y v owner := by
  have termEq : decode (readbackTree domain).erase = t := by
    rw [readbackTree_erase,readback_eq_of_matches domain matching,decode_encode]
  unfold cell
  rw [termEq]
  have scanned (edges : List (AG.Endpoint g)) : visits s x y edges = true ↔ s.Visits x y edges := by
    simp [visits,Site.Visits,infixAt_iff]
  constructor
  · intro mem
    obtain ⟨w,_,found⟩ := List.mem_filterMap.mp mem
    obtain ⟨b,bound,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨edges,hit,pass⟩ := Option.bind_eq_some_iff.mp rest
    cases ok : visits s x y edges with
    | false => simp [ok,guard] at pass; contradiction
    | true =>
      obtain ⟨rfl,rfl⟩ : w = v ∧ b = owner := by simpa [ok,guard] using pass
      exact ⟨edges,(LampingBindingCursor.between_iff domain matching bound).mp hit,(scanned _).mp ok⟩
  · rintro ⟨edges,loop,seen⟩
    have bound := (LampingBindingCursor.binding_iff matching).mpr ⟨edges,loop⟩
    have bound' : Source.binderAt (FiniteSourceHistory.initial t).erase v = some owner := by
      simpa [FiniteSourceHistory.initial_erase] using bound
    obtain ⟨_,mark⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total _ bound').1
    have hit := (LampingBindingCursor.between_iff domain matching bound).mpr loop
    exact List.mem_filterMap.mpr ⟨v,SourceMarkWords.address_mem mark,by simp [bound,hit,(scanned _).mpr seen,guard]⟩

/-- A proposed owner is checked before exposing the physical loop. In
    particular two valid cursor addresses need not form a binding. -/
def readLoop (tree : Tree g) (v owner : Addr) : Option (List (AG.Endpoint g)) := do
  guard (Source.binderAt (decode tree.erase) v == some owner)
  between tree v owner

theorem readLoop_iff (domain : ReadbackDomain g root) (matching : Matches g root (encode t)) :
    readLoop (readbackTree domain) v owner = some edges ↔ LexicalLoop g root v owner edges := by
  have termEq : decode (readbackTree domain).erase = t := by
    rw [readbackTree_erase,readback_eq_of_matches domain matching,decode_encode]
  by_cases bound : Source.binderAt t v = some owner
  · simpa [readLoop,termEq,bound,guard] using LampingBindingCursor.between_iff (edges := edges) domain matching bound
  · have absent : ¬ LexicalLoop g root v owner edges :=
      fun loop => bound ((LampingBindingCursor.binding_iff matching).mpr ⟨_,loop⟩)
    simp [readLoop,termEq,bound,guard,absent,bind,failure]

theorem readLoop_some_iff (domain : ReadbackDomain g root) (matching : Matches g root (encode t)) :
    (readLoop (readbackTree domain) v owner).isSome = true ↔
      LampingProjection.AccessBinds g root v owner := by
  rw [Option.isSome_iff_exists,LampingProjection.accessBinds_iff _ _ matching,LampingBindingCursor.binding_iff matching]
  exact exists_congr fun _ => readLoop_iff domain matching

/-- Run the finite four-port query on any executable endpoint of a finite
    closed-source projection. The marked source history is reconstructed from
    the given graph trace and shared across all fan sites and cells. -/
theorem projected_cells {t : Term} (ct : t.Closed)
    (target : ExecutableNet (Boundary (Lambda.Labelled.initLabels (encode t)).erase))
    (tr : GraphTrace (ActualNet.initial (Lambda.Labelled.initLabels (encode t)).erase) target.graph schemas) :
    letI := target.nodeEquality
    letI := target.wireEquality
    ∃ u ps, ∃ domain : ReadbackDomain target.graph.net (.inl ()),
      FiniteSourceHistory.run (FiniteSourceHistory.initial t) ps = some u ∧ t.Reduces u.erase ∧
      (∀ v owner edges, readLoop (readbackTree domain) v owner = some edges ↔
        Source.binderAt u.erase v = some owner ∧ LexicalLoop target.graph.net (.inl ()) v owner edges) ∧
      ∀ s x y v owner, (v,owner) ∈ cell (readbackTree domain) s x y ↔
        ∃ edges, readLoop (readbackTree domain) v owner = some edges ∧ s.Visits x y edges := by
  letI := target.nodeEquality
  letI := target.wireEquality
  have closed : Lambda.Closed (Lambda.Labelled.initLabels (encode t)).erase := by
    rw [Lambda.Labelled.erase_initLabels]
    exact (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨_,history,u,_,_,replay,_,reduct,matching,_⟩ := LampingProjection.project ct target.graph tr
  let domain := LampingBindingCursor.trace_domain closed tr
  refine ⟨u,_,domain,replay,reduct,?_,?_⟩
  · intro v owner edges
    rw [readLoop_iff domain matching]
    exact ⟨fun h => ⟨(LampingBindingCursor.binding_iff matching).mpr ⟨_,h⟩,h⟩,And.right⟩
  · intro s x y v owner
    rw [mem_cell domain matching]
    exact exists_congr fun edges => and_congr_left fun _ => (readLoop_iff domain matching).symm

theorem off_diagonal (domain : ReadbackDomain g root) (matching : Matches g root (encode t))
    (hit : (v,owner) ∈ cell (readbackTree domain) s x y) (off : x ≠ y) :
    (g.label s.left.val).index ≠ (g.label s.right.val).index := by
  have support := supported ((mem_cell domain matching).mp hit)
  intro equal
  simp [equal,Patch.supports_ann,off] at support

def lookup (target : ExecutableNet B) (root : B) (domain : ReadbackDomain target.graph.net root)
    (v owner : Addr) : Option (List (AG.Endpoint target.graph.net)) := by
  letI := target.nodeEquality
  letI := target.wireEquality
  exact readLoop (readbackTree domain) v owner

theorem lookup_some (target : ExecutableNet B) (domain : ReadbackDomain target.graph.net root)
    (matching : Matches target.graph.net root (encode t)) :
    (lookup target root domain v owner).isSome = true ↔ LampingProjection.AccessBinds target.graph.net root v owner := by
  letI := target.nodeEquality
  letI := target.wireEquality
  exact readLoop_some_iff domain matching

/-- Pull a proposed binding back through each fan's own source history and
    check the branch admitted by the corresponding native auxiliary port. -/
def AdmittedByPorts (net : S8S10.Net Tag) (key : ProducerBindingTransport.Key)
    (s u z : Development.Marked) (xs ys : List Addr) (i j : Bool) (v b : Addr) : Prop :=
  ∃ left right a c, LampingProducerPorts.positive net u key.1 i = some left ∧
    LampingProducerPorts.negative net s z key.2 j = some right ∧
    LampingResidualOrigins.wire u xs v b = some a ∧ LampingResidualOrigins.wire z ys v b = some c ∧
    left.admits s u a.1.1 a.2.1 = true ∧ right.admits s z c.1.1 c.2.1 = true

/-- One reachable Flatency graph interprets all four cells of a certified
    source table. A cell records exactly the rooted lexical loops admitted by
    both native ports. The statement imposes no shape on those loops. -/
theorem reference_loops (ref : LampingPrefixMeaning.ReferenceTable t r pos neg cells) :
    ∃ key s p u q z xs ys, ∃ graph : ActualNet (Boundary (encode t)),
      ProducerBindingTransport.key r pos neg = some key ∧
      LampingJoinedPorts.events r.initialNet s key = some ((p,u),(q,z)) ∧
      GraphReachable (ActualNet.initial (encode t)) graph ∧
      cells = LampingJoinedPorts.table r.initialNet s key xs ys ∧
      ∀ i j v b, (∃ ws, cells i j = some ws ∧ (v,b) ∈ ws) ↔
        (∃ edges, LexicalLoop graph.net (.inl ()) v b edges) ∧
          AdmittedByPorts r.initialNet key s u z xs ys i j v b := by
  obtain ⟨key,named,mid,past,s,_,read⟩ := ref
  obtain ⟨_,p,u,q,z,found,_,_,_,_,_,_,_,w,_,_,eq⟩ := read
  obtain ⟨a,_,last⟩ := LampingProjection.replay_history w.left.derivation.valid
    (congrArg LampingProjection.encode (FiniteSourceHistory.initial_erase u.erase))
  have matching : Matches w.graph.net (.inl ()) (encode a.erase) := last.symm ▸ w.matching
  refine ⟨key,s,p,u,q,z,_,_,w.graph,named,found,w.reachable,eq.symm,?_⟩
  intro i j v b
  rw [← eq]
  exact (LampingJoinedPorts.graph_cell found w.left w.right w.matching).trans
    (and_congr ((LampingProjection.accessBinds_iff _ _ matching).trans
      (LampingBindingCursor.binding_iff matching)) Iff.rfl)

end S8S10.PortOrigin.LampingRootFanBindings
