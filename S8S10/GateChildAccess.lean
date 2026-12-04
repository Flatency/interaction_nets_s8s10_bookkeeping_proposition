import S8S10.GateChildOrigin
import S8S10.OperandAccess

namespace S8S10.PortOrigin.GateChildAccess

open Source (Addr binderAt)
open Development (Mark Marked)
open GroupedLambdaSockets (Sockets)
open GateChildOrigin (twins compose intersect)
open FiniteSourceHistory (initial run)
open SourceReportSchedules (Reports)
open Lamping.AG (ActualNet Boundary GraphTrace Matches)
open LampingProjection (encode AccessBinds)
open LampingCheckpointWires (after seed)
open SparseAccessSpecification (inputAccess)

abbrev Edge := Addr → Addr → Prop
noncomputable def view (early late : Edge) (t : Term) (s u : Marked) (b : Bool) (q : Sockets) :=
  compose s b (OperandAccess.view early t s q) (SparseAccessSpecification.fullView late t u (twins q))

noncomputable def wires (early late : Edge) (t : Term) (s u : Marked) (b : Bool) (q : Sockets) (i j : Bool) :=
  intersect s (OperandAccess.readWires early t s q i b) (SparseAccessSpecification.readWires late t u (twins q) i j)

theorem view_eq (old : ∀ v a, early v a ↔ binderAt s.erase v = some a)
    (now_ : ∀ v a, late v a ↔ binderAt u.erase v = some a) :
    view early late t s u b q = GateChildOrigin.observe t s u b q := by
  simp only [view,GateChildOrigin.observe,OperandAccess.view_eq old,SparseAccessSpecification.view_eq now_]

theorem wires_eq (old : ∀ v a, early v a ↔ binderAt s.erase v = some a)
    (now_ : ∀ v a, late v a ↔ binderAt u.erase v = some a) :
    wires early late t s u b q i j = GateChildOrigin.wires t s u b q i j := by
  simp only [wires,GateChildOrigin.wires,OperandAccess.read_eq old,SparseAccessSpecification.wires_eq now_]

/-- The two access relations start at the same upstream input graph and
    follow the prefix and the prefix followed by the delay, respectively. -/
def graphReports : Reports := fun t g k xs w => ∃ b q pre suf s u, GateChildOrigin.decode g k = some (b,q) ∧
  xs = pre ++ suf ∧ run (initial t) pre = some s ∧ run s suf = some u ∧
  let early := inputAccess t pre s
  let late := inputAccess t xs u
  (w = view early late t s u b q ∨ ∃ i j, (wires early late t s u b q i j).isEmpty = false ∧
    w = SparseBindingEvidence.single i j (wires early late t s u b q i j))

theorem report_iff (ct : t.Closed) : graphReports t g k xs w ↔ GateChildOrigin.reports t g k xs w := by
  unfold graphReports GateChildOrigin.reports
  apply exists_congr; intro b; apply exists_congr; intro q; apply exists_congr; intro pre
  apply exists_congr; intro suf; apply exists_congr; intro s; apply exists_congr; intro u
  apply and_congr_right; intro _; apply and_congr_right; rintro rfl
  apply and_congr_right; intro head; apply and_congr_right; intro tail
  have finish : run (initial t) (pre++suf) = some u := by simp [FiniteSourceHistory.run_append,head,tail]
  have old (v a : Addr) := AddressWireTransport.input (v := v) (a := a) ct head
  have now_ (v a : Addr) := AddressWireTransport.input (v := v) (a := a) ct finish
  dsimp only
  simp only [inputAccess,view_eq old now_,wires_eq old now_]

/-- A retained pair of marks names a current lexical wire and both of its
    checkpoint ancestors. The ancestor was an observed gate operand wire. -/
theorem residual (head : run (initial t) pre = some s) (tail : run s suf = some u)
    (mem : (x,binder) ∈ GateChildOrigin.wires t s u side q i j) :
    ∃ x₀ b₀ v a, RepeatedSource.markAt u v = some x ∧ RepeatedSource.markAt u a = some binder ∧
      CheckpointPortDescendants.edge s suf x₀ b₀ v a ∧ (x₀,b₀) ∈ GateOperandSource.wires t s q i side := by
  obtain ⟨cur,⟨x₀,b₀⟩,parents,old⟩ := GateChildOrigin.mem_wires.mp mem
  obtain ⟨_,_,_,_,⟨a,y,body⟩,p,⟨c,z,inside⟩,n,rfl,v,leaf,lex⟩ := SparseGroupedSource.mem_wires.mp cur
  have lam := (GroupedSocketDomain.shell_iff.mp p).2.1
  have neg := (GroupedSocketDomain.shell_iff.mp n).2.1
  obtain ⟨rel,idx,rfl,atLeaf⟩ := (LambdaSocketGeometry.leaf_iff _).mp leaf
  have atV : RepeatedSource.markAt u ((c ++ [.body]) ++ rel) = some x := by
    have relVar : RepeatedSource.markAt inside rel = some x := by
      simpa using (DynamicBinderPorts.under atLeaf []).trans (show RepeatedSource.markAt (.var x idx) [] = some x from rfl)
    simpa using (DynamicBinderPorts.under neg (.body :: rel)).trans relVar
  have atB : RepeatedSource.markAt u a = some binder := by
    simpa using (DynamicBinderPorts.under lam []).trans (show RepeatedSource.markAt (.lam binder body) [] = some binder from rfl)
  obtain ⟨_,vx,h⟩ := Option.bind_eq_some_iff.mp parents
  obtain ⟨_,bx,e⟩ := Option.bind_eq_some_iff.mp h
  cases e
  exact ⟨x₀,b₀,_,a,atV,atB,(CheckpointPortDescendants.edge_iff tail).mpr
    ⟨lex,(CheckpointCopyWords.same_ancestor head tail atV).symm.trans vx,
      (CheckpointCopyWords.same_ancestor head tail atB).symm.trans bx⟩,old⟩

/-- One actual graph prefix supplies the binding relation at a single
    checkpoint. Any administrative continuation preserves it. Both factors
    can then be read on arbitrary consecutive source continuations. -/
theorem projected (ct : t.Closed) {G : ActualNet (Boundary (Lamping.Lambda.Labelled.initLabels (encode t)).erase)}
    (trace : GraphTrace (ActualNet.initial _) G schemas) :
    ∃ ps base, run (initial t) ps = some base ∧ ∀ {H steps}, GraphTrace G H steps →
      LampingAdministrativeBindings.Administrative steps → ∀ {pre suf s u}, run base pre = some s → run s suf = some u →
      let edges := seed base (AccessBinds H.net (.inl ()))
      let early := AddressWireTransport.atAddress s (after edges base pre)
      let late := AddressWireTransport.atAddress u (after edges base (pre++suf))
      ∀ b q, view early late t s u b q = GateChildOrigin.observe t s u b q ∧
        ∀ i j, wires early late t s u b q i j = GateChildOrigin.wires t s u b q i j := by
  obtain ⟨ps,base,ran,all_⟩ := AddressWireTransport.projected ct trace
  refine ⟨ps,base,ran,fun {H steps} admin quiet {pre suf s u} head tail => ?_⟩
  have finish : run base (pre++suf) = some u := by simp [FiniteSourceHistory.run_append,head,tail]
  exact fun _ _ => ⟨view_eq (all_ admin quiet head) (all_ admin quiet finish),
    fun _ _ => wires_eq (all_ admin quiet head) (all_ admin quiet finish)⟩

open GateOperandSource (snapshot tickets operandVar row)
open GroupedSelfLive (src closed)

/-- The very same physical graph exposes all four parent wires and both
    diagonal child tables, including the full dynamic variable and binder marks. -/
theorem common_graph : ∃ G : ActualNet (Boundary (encode src)),
    Lamping.AG.GraphReachable (ActualNet.initial (encode src)) G ∧
    let edge := fun v a => ∃ es, LampingBindingCursor.LexicalLoop G.net (.inl ()) v a es
    (∀ i j, OperandAccess.view edge src snapshot tickets i j = some [(operandVar i j,row i)]) ∧
    ∀ b i j, view edge edge src snapshot snapshot b tickets i j = some (if i = j then [(operandVar i b,row i)] else []) := by
  obtain ⟨G,reach,m⟩ := SparseGroupedReplay.family_graph closed SparseGroupedReplay.frozen_family SparseGroupedSource.ran
  have lex (v a : Addr) := (LampingBindingCursor.binding_iff (v := v) (owner := a) m).symm
  exact ⟨G,reach,fun i j => (congrFun (congrFun (OperandAccess.view_eq lex) i) j).trans (GateOperandSource.exact_cells i j),
    fun b i j => (congrFun (congrFun (view_eq lex lex) i) j).trans (GateChildOrigin.exact_cells b i j)⟩

end S8S10.PortOrigin.GateChildAccess
