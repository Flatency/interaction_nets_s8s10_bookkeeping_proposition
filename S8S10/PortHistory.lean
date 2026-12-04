import S8S10.GateChildAccess
import S8S10.CheckpointAncestorComposition

namespace S8S10.PortOrigin.PortHistory

open Development (Marked Mark)
open Source (Addr)
open FiniteSourceHistory (initial run Reach)
open GroupedLambdaSockets (Sockets)
open FanJointWitness (Cells)
open SparseBindingEvidence (single)
open EagerBodySources (parents)

abbrev Wire := Mark × Mark
inductive Window where
  | body (tickets : Sockets)
  | operand (tickets : Sockets)

structure Table where
  visible : Cells
  wires : Bool → Bool → List Wire

def Window.source (w : Window) (t : Term) (s : Marked) : Table :=
  match w with
  | .body k => ⟨SparseGroupedSource.observe t s k,SparseGroupedSource.wires t s k⟩
  | .operand k => ⟨GateOperandSource.observe t s k,GateOperandSource.wires t s k⟩

noncomputable def Window.graph (w : Window) (edge : Addr → Addr → Prop) (t : Term) (s : Marked) : Table :=
  match w with
  | .body k => ⟨SparseAccessSpecification.fullView edge t s k,SparseAccessSpecification.readWires edge t s k⟩
  | .operand k => ⟨OperandAccess.view edge t s k,OperandAccess.readWires edge t s k⟩

theorem Window.same (lex : ∀ v a, edge v a ↔ Source.binderAt s.erase v = some a) (w : Window) :
    w.graph edge t s = w.source t s := by
  cases w with
  | body k => simp only [graph,source,SparseAccessSpecification.view_eq lex,funext fun i => funext fun j =>
      SparseAccessSpecification.wires_eq (t := t) (k := k) (i := i) (j := j) lex]
  | operand k => simp only [graph,source,OperandAccess.view_eq lex,funext fun i => funext fun j =>
      OperandAccess.read_eq (t := t) (k := k) (i := i) (j := j) lex]

def Table.extend (past now_ : Table) (s : Marked) (side : Bool) : Table :=
  ⟨GateChildOrigin.compose s side past.visible now_.visible,fun i j =>
     GateChildOrigin.intersect s (past.wires i side) (now_.wires i j)⟩

theorem Table.extend_mem {old cur : Table} : z ∈ (old.extend cur s side).wires i j ↔
    z ∈ cur.wires i j ∧ ∃ p, parents s z = some p ∧ p ∈ old.wires i side := by
  simp [extend,GateChildOrigin.intersect,Option.any_eq_true]

/-- A positive output of COMM keeps the positive arm and fixes one column
    of the former meeting. Each further crossing can impose another window. -/
inductive Plan where
  | start (now_ : Window)
  | cross (past : Plan) (side : Bool) (now_ : Window)

def Plan.last : Plan → Window
  | .start w | .cross _ _ w => w

/-- These witnesses contain only legal reductions of the original marked
    source. In particular two adjacent windows cannot choose unrelated
    source histories. Empty segments are allowed. -/
inductive History (t : Term) : Plan → List Addr → Marked → Type where
  | start (w : Window) {ps s} (legal : run (initial t) ps = some s) : History t (.start w) ps s
  | cross {q ps s ds u} (old : History t q ps s) (side : Bool) (w : Window)
      (legal : run s ds = some u) : History t (.cross q side w) (ps ++ ds) u

theorem History.legal (h : History t q ps s) : run (initial t) ps = some s := by
  induction h with
  | start _ r => exact r
  | cross old _ _ suffix_ ih => simp [FiniteSourceHistory.run_append,ih,suffix_]

abbrev Read := Window → List Addr → Marked → Table

def History.read (h : History t q ps s) (get : Read) : Table :=
  match h with
  | @History.start _ w ps s _ => get w ps s
  | @History.cross _ _ ps s ds u old b w _ => (old.read get).extend (get w (ps ++ ds) u) s b

def sourceRead (t : Term) : Read := fun w _ s => w.source t s

noncomputable def graphRead (t : Term) : Read := fun w ps s => w.graph (SparseAccessSpecification.inputAccess t ps s) t s

theorem History.read_congr (h : History t q ps s) {a b : Read}
    (eq : ∀ w xs u, run (initial t) xs = some u → a w xs u = b w xs u) : h.read a = h.read b := by
  induction h with
  | start w r => exact eq w _ _ r
  | cross old side w r ih =>
    simp only [read,ih,eq w _ _ (History.cross old side w r).legal]

theorem History.graph_eq (ct : t.Closed) (h : History t q ps s) : h.read (graphRead t) = h.read (sourceRead t) :=
  h.read_congr (fun w _ _ legal => w.same (fun _ _ => AddressWireTransport.input ct legal))

def Table.Emits (r : Table) (w : Cells) :=
  w = r.visible ∨ ∃ i j, (r.wires i j).isEmpty = false ∧ w = single i j (r.wires i j)

abbrev Decoder := Net Tag → ProducerBindingTransport.Key → Option Plan

def reports (read : Term → Read) (decode : Decoder) : SourceReportSchedules.Reports := fun t g k ps w =>
  ∃ q s, decode g k = some q ∧ ∃ h : History t q ps s, (h.read (read t)).Emits w

theorem reports_eq {decode : Decoder} (ct : t.Closed) :
    reports graphRead decode t g k ps w ↔ reports sourceRead decode t g k ps w := by
  simp only [reports,History.graph_eq ct]

end S8S10.PortOrigin.PortHistory
