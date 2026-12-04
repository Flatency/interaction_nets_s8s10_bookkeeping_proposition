import S8S10.CopiedGateSource
import S8S10.GateChildAccess
import S8S10.CopiedGateFront

namespace S8S10.PortOrigin.CopiedGateAccess

open Development (Mark Marked)
open Source (Addr binderAt)
open FiniteSourceHistory (initial run)
open CopiedGateSource (Decoder Ports)
open SparseAccessSpecification (inputAccess)
open LampingProjection (encode AccessBinds)
open Lamping.AG (ActualNet Boundary GraphTrace)
open LampingCheckpointWires (seed after)
open SourceReportSchedules (Reports)

noncomputable def view (early late : GateChildAccess.Edge) (t : Term) (s u : Marked) (d : Ports) :=
  GateChildOrigin.compose s d.1 (OperandAccess.view early t s d.2.1) (OperandAccess.view late t u d.2.2)

noncomputable def wires (early late : GateChildAccess.Edge) (t : Term) (s u : Marked) (d : Ports) (i j : Bool) :=
  GateChildOrigin.intersect s (OperandAccess.readWires early t s d.2.1 i d.1) (OperandAccess.readWires late t u d.2.2 i j)

theorem view_eq (old : ∀ v a, early v a ↔ binderAt s.erase v = some a)
    (now_ : ∀ v a, late v a ↔ binderAt u.erase v = some a) : view early late t s u d = CopiedGateSource.observe t s u d := by
  simp only [view,CopiedGateSource.observe,OperandAccess.view_eq old,OperandAccess.view_eq now_]

theorem wires_eq (old : ∀ v a, early v a ↔ binderAt s.erase v = some a)
    (now_ : ∀ v a, late v a ↔ binderAt u.erase v = some a) :
    wires early late t s u d i j = CopiedGateSource.wires t s u d i j := by
  simp only [wires,CopiedGateSource.wires,OperandAccess.read_eq old,OperandAccess.read_eq now_]

def graphReports (decode : Decoder) : Reports := fun t g k xs w => ∃ d pre suf s u, decode g k = some d ∧
  xs = pre ++ suf ∧ run (initial t) pre = some s ∧ run s suf = some u ∧
  let early := inputAccess t pre s
  let late := inputAccess t xs u
  (w = view early late t s u d ∨ ∃ i j, (wires early late t s u d i j).isEmpty = false ∧
    w = SparseBindingEvidence.single i j (wires early late t s u d i j))

theorem report_iff {decode : Decoder} (ct : t.Closed) :
    graphReports decode t g k xs w ↔ CopiedGateSource.reports decode t g k xs w := by
  unfold graphReports CopiedGateSource.reports
  apply exists_congr; intro d; apply exists_congr; intro pre; apply exists_congr; intro suf
  apply exists_congr; intro s; apply exists_congr; intro u
  apply and_congr_right; intro _; apply and_congr_right; rintro rfl
  apply and_congr_right; intro head; apply and_congr_right; intro tail
  have finish : run (initial t) (pre++suf) = some u := by simp [FiniteSourceHistory.run_append,head,tail]
  have old (v a : Addr) := AddressWireTransport.input (v := v) (a := a) ct head
  have now_ (v a : Addr) := AddressWireTransport.input (v := v) (a := a) ct finish
  dsimp only
  simp only [inputAccess,view_eq old now_,wires_eq old now_]

/-- Both endpoint ancestors of a present operand wire form the earlier operand
    wire that admitted it. The descendant relation replays the actual suffix. -/
theorem residual (head : run (initial t) pre = some s) (tail : run s suf = some u)
    (mem : (x,binder) ∈ CopiedGateSource.wires t s u d i j) :
    ∃ x₀ b₀ v a, RepeatedSource.markAt u v = some x ∧ RepeatedSource.markAt u a = some binder ∧
      CheckpointPortDescendants.edge s suf x₀ b₀ v a ∧ (x₀,b₀) ∈ GateOperandSource.wires t s d.2.1 i d.1 := by
  obtain ⟨cur,⟨x₀,b₀⟩,parents,old⟩ := CopiedGateSource.mem_wires.mp mem
  obtain ⟨_,_,_,_,⟨a,y,body⟩,p,⟨c,z,inside⟩,n,rfl,v,leaf,lex⟩ := GateOperandSource.mem_wires.mp cur
  have lam := (GroupedSocketDomain.shell_iff.mp p).2.1
  obtain ⟨⟨f,app⟩,_⟩ := GateOperandSource.application_iff.mp n
  obtain ⟨rel,idx,rfl,atLeaf⟩ := (LambdaSocketGeometry.leaf_iff _).mp leaf
  have atV : RepeatedSource.markAt u ((c ++ [.arg]) ++ rel) = some x := by
    have relVar : RepeatedSource.markAt inside rel = some x := by
      simpa using (DynamicBinderPorts.under atLeaf []).trans (show RepeatedSource.markAt (.var x idx) [] = some x from rfl)
    simpa using (DynamicBinderPorts.under app (.arg :: rel)).trans relVar
  have atB : RepeatedSource.markAt u a = some binder := by
    simpa using (DynamicBinderPorts.under lam []).trans (show RepeatedSource.markAt (.lam binder body) [] = some binder from rfl)
  obtain ⟨_,vx,h⟩ := Option.bind_eq_some_iff.mp parents
  obtain ⟨_,bx,e⟩ := Option.bind_eq_some_iff.mp h
  cases e
  exact ⟨x₀,b₀,_,a,atV,atB,(CheckpointPortDescendants.edge_iff tail).mpr
    ⟨lex,(CheckpointCopyWords.same_ancestor head tail atV).symm.trans vx,
      (CheckpointCopyWords.same_ancestor head tail atB).symm.trans bx⟩,old⟩

/-- One projected finite upstream trace supplies the shared binding relation
    for all later source checkpoints. It need not reach a normal form. -/
theorem projected (ct : t.Closed) {G : ActualNet (Boundary (Lamping.Lambda.Labelled.initLabels (encode t)).erase)}
    (trace : GraphTrace (ActualNet.initial _) G schemas) :
    ∃ ps base, run (initial t) ps = some base ∧ ∀ {H steps}, GraphTrace G H steps →
      LampingAdministrativeBindings.Administrative steps → ∀ {pre suf s u}, run base pre = some s → run s suf = some u →
      let edges := seed base (AccessBinds H.net (.inl ()))
      let early := AddressWireTransport.atAddress s (after edges base pre)
      let late := AddressWireTransport.atAddress u (after edges base (pre++suf))
      ∀ d, view early late t s u d = CopiedGateSource.observe t s u d ∧
        ∀ i j, wires early late t s u d i j = CopiedGateSource.wires t s u d i j := by
  obtain ⟨ps,base,ran,all_⟩ := AddressWireTransport.projected ct trace
  refine ⟨ps,base,ran,fun {H steps} admin quiet {pre suf s u} head tail => ?_⟩
  have finish : run base (pre++suf) = some u := by simp [FiniteSourceHistory.run_append,head,tail]
  exact fun _ => ⟨view_eq (all_ admin quiet head) (all_ admin quiet finish),
    fun _ _ => wires_eq (all_ admin quiet head) (all_ admin quiet finish)⟩

open GroupedSelfLive (src closed)
open GateOperandSource (tickets row operandVar snapshot)

/-- One reachable graph simultaneously witnesses the four parent bindings and
    each of the two copied-gate diagonals. Each occupied cell keeps its marks. -/
theorem common_graph : ∃ G : ActualNet (Boundary (encode src)),
    Lamping.AG.GraphReachable (ActualNet.initial (encode src)) G ∧
    let edge := fun v a => ∃ es, LampingBindingCursor.LexicalLoop G.net (.inl ()) v a es
    (∀ i j, OperandAccess.view edge src snapshot tickets i j = some [(operandVar i j,row i)]) ∧
    ∀ b i j, view edge edge src snapshot snapshot (CopiedGateSource.examplePorts b) i j =
      some (if i = j then [(operandVar i b,row i)] else []) := by
  obtain ⟨G,reach,m⟩ := SparseGroupedReplay.family_graph closed SparseGroupedReplay.frozen_family SparseGroupedSource.ran
  have lex (v a : Addr) := (LampingBindingCursor.binding_iff (v := v) (owner := a) m).symm
  exact ⟨G,reach,fun i j => (congrFun (congrFun (OperandAccess.view_eq lex) i) j).trans (GateOperandSource.exact_cells i j),
    fun b i j => (congrFun (congrFun (view_eq lex lex) i) j).trans (CopiedGateSource.exact_cells b i j)⟩

/-- Instantiate the source/graph equality on both actual decoded front
    geometries. The source choice is derived before this specialization. -/
theorem at_key (marked : BodyPlacementAudit.expected A = true) (body : A GateOperandPlacements.argumentBody = false) (b : Bool) :
    SourceReportSchedules.Selects (PositiveReportSupport.confirmed (graphReports CopiedGateFront.decode)) src
      (compileRoot A src) (GateOperandPlacements.copiedGate b) true := by
  have pins : CopiedGateFront.decode (compileRoot A src) (GateOperandPlacements.copiedGate b) =
      some (CopiedGateSource.examplePorts b) := CopiedGateFront.at_key marked body b
  obtain ⟨ps,w,rd,sel⟩ := CopiedGateSource.confirmed_ann pins
  exact ⟨ps,w,(ConfirmedLampingSpec.confirmed_congr (fun _ _ => report_iff closed)).mpr rd,sel⟩

end S8S10.PortOrigin.CopiedGateAccess
