import S8S10.GateOperandSource
import S8S10.SparseAccessSpecification
import S8S10.SparseGroupedReplay

namespace S8S10.PortOrigin.OperandAccess

open Source (Addr binderAt)
open Development (Mark Marked)
open GroupedLambdaSockets (Sockets Shell shells)
open GateOperandSource (applications wires observe reports Decoder appExposed)
open SparseGroupedSource (exposed candidates Wire)
open SparseBindingEvidence (single)
open LampingProjection (encode AccessBinds)
open Lamping.AG (ActualNet Boundary GraphTrace Matches)
open FiniteSourceHistory (initial run)
open SourceReportSchedules (Reports)

/-- Keep multiplicity and order of all operand leaves. Only the proposed
    lexical edge is tested by the graph. All copy tickets come from the two
    native output ports independently. -/
noncomputable def readWires (edge : Addr → Addr → Prop) (t : Term) (s : Marked) (k : Sockets) (i j : Bool) :
    List GateOperandSource.Wire := by
  classical
  exact (candidates t s (k.positive.get i)).flatMap fun p =>
    ((k.negative.get j).flatMap (applications t s)).flatMap fun a =>
      (LambdaSocketRows.leaves (a.1 ++ [.arg]) a.2.2).filterMap fun (v,x) =>
        if edge v p.1 then some (x,p.2.1) else none

theorem read_eq (lex : ∀ v a, edge v a ↔ binderAt s.erase v = some a) :
    readWires edge t s k i j = wires t s k i j := by
  classical
  unfold readWires wires
  have eq (p : Shell) : (fun a : Shell => (LambdaSocketRows.leaves (a.1 ++ [.arg]) a.2.2).filterMap
      (fun (v,x) => if edge v p.1 then some (x,p.2.1) else none)) = GateOperandSource.between s p := by
    funext a; simp only [GateOperandSource.between,lex,beq_iff_eq]
  simp only [eq]

noncomputable def view (edge : Addr → Addr → Prop) (t : Term) (s : Marked) (k : Sockets) : FanJointWitness.Cells :=
  fun i j => if exposed t s (k.positive.get i) && appExposed t s (k.negative.get j)
    then some (readWires edge t s k i j) else none

theorem view_eq (lex : ∀ v a, edge v a ↔ binderAt s.erase v = some a) :
    view edge t s k = GateOperandSource.observe t s k := by
  funext i j; simp only [view,GateOperandSource.observe,read_eq lex]

/-- An ordinary source step need not finish a Lévy family. The edge relation
    is transported from the initial actual graph along exactly this script. -/
def graphReports (decode : Decoder) : Reports := fun t g id ps w =>
  ∃ k s, decode g id = some k ∧ run (initial t) ps = some s ∧
    let edge := SparseAccessSpecification.inputAccess t ps s
    (w = view edge t s k ∨ ∃ i j, (readWires edge t s k i j).isEmpty = false ∧
      w = single i j (readWires edge t s k i j))

theorem report_iff {decode : Decoder} (ct : t.Closed) : graphReports decode t g k ps w ↔ reports decode t g k ps w := by
  unfold graphReports reports
  apply exists_congr; intro tickets; apply exists_congr; intro s
  apply and_congr_right; intro _; apply and_congr_right; intro ran
  dsimp only
  have eq (v a : Addr) := AddressWireTransport.input (v := v) (a := a) ct ran
  simp only [SparseAccessSpecification.inputAccess,view_eq eq,read_eq eq]

/-- The same graph accounts for every queried arm of both port shapes, even
    when one of the two observations is partial. -/
theorem matched {B : Type} [Lamping.Graph.FiniteNames B] (G : ActualNet B) (root : B)
    (m : Matches G.net root (encode s.erase)) (t : Term) :
    let edge := fun v a => ∃ es, LampingBindingCursor.LexicalLoop G.net root v a es
    ∀ k, (∀ i j, readWires edge t s k i j = wires t s k i j) ∧
      view edge t s k = GateOperandSource.observe t s k ∧
      SparseAccessSpecification.fullView edge t s k = SparseGroupedSource.observe t s k := by
  have lex (v a : Addr) := (LampingBindingCursor.binding_iff (v := v) (owner := a) m).symm
  exact fun k => ⟨fun _ _ => read_eq lex,view_eq lex,SparseAccessSpecification.view_eq lex⟩

/-- All comparisons use one marked snapshot projected by a finite actual
    trace. The result does not require the term to normalize. -/
theorem projected (ct : t.Closed) {G : ActualNet (Boundary (Lamping.Lambda.Labelled.initLabels (encode t)).erase)}
    (pre : GraphTrace (ActualNet.initial _) G schemas) :
    ∃ ps s, run (initial t) ps = some s ∧
      let edge := fun v a => ∃ es, LampingBindingCursor.LexicalLoop G.net (.inl ()) v a es
      ∀ k, (∀ i j, readWires edge t s k i j = wires t s k i j) ∧
        view edge t s k = GateOperandSource.observe t s k ∧
        SparseAccessSpecification.fullView edge t s k = SparseGroupedSource.observe t s k := by
  obtain ⟨_,_,s,_,_,ran,_,_,m,_⟩ := LampingProjection.project ct G pre
  exact ⟨_,s,ran,matched G _ m _⟩

open GateOperandSource (operandPath operandVar rowPath row tickets snapshot)
open GroupedSelfLive (src closed)

/-- The four marked wires from the operand and the two diagonal lambda-body
    tables coexist in one physical graph after the same two source betas. -/
theorem common_graph : ∃ G : ActualNet (Boundary (encode src)),
    Lamping.AG.GraphReachable (ActualNet.initial (encode src)) G ∧
    let edge := fun v a => ∃ es, LampingBindingCursor.LexicalLoop G.net (.inl ()) v a es
    (∀ i j, edge (operandPath i j) (rowPath i) ∧
      ∀ a, edge (operandPath i j) a ↔ a = rowPath i) ∧
    (∀ i j, view edge src snapshot tickets i j = some [(operandVar i j,row i)]) ∧
    ∀ b i j, (∃ x m, SparseGroupedSource.GraphWire G.net (.inl ()) src snapshot
      (GroupedConservativeGap.sockets b) i j x m) ↔ i = j := by
  obtain ⟨G,reach,m⟩ := SparseGroupedReplay.family_graph closed SparseGroupedReplay.frozen_family SparseGroupedSource.ran
  refine ⟨G,reach,⟨?_,?_,?_⟩⟩
  · intro i j
    have owner := (GateOperandSource.bound i j).2.2
    exact ⟨(LampingBindingCursor.binding_iff m).mp owner,fun a => by
      dsimp only
      rw [← LampingBindingCursor.binding_iff m,owner,Option.some.injEq,eq_comm]⟩
  · intro i j
    have eq := (matched G _ m src tickets).2.1
    exact (congrFun (congrFun eq i) j).trans (GateOperandSource.exact_cells i j)
  · intro b i j
    constructor
    · rintro ⟨x,y,hit⟩
      exact (SparseGroupedSource.diagonal b i j).mp ⟨(x,y),_,_,SparseGroupedSource.ran,
        (SparseGroupedSource.graph_iff m).mpr hit⟩
    · rintro rfl
      have nz : (SparseGroupedSource.wires src snapshot (GroupedConservativeGap.sockets b) i i).isEmpty = false := by
        cases b <;> cases i <;> decide +kernel
      obtain ⟨⟨x,y⟩,hit⟩ := List.isEmpty_eq_false_iff_exists_mem.mp nz
      exact ⟨x,y,(SparseGroupedSource.graph_iff m).mp hit⟩

end S8S10.PortOrigin.OperandAccess
