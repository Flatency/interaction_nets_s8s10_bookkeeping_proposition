import S8S10.GateOperandFront
import S8S10.GateOperandSource
import S8S10.GateOperandSchedules

namespace S8S10.PortOrigin.GateChildOrigin

open ProducerBindingTransport (Key)
open SocketCausality (Tree)
open GroupedLambdaSockets (Sockets)
open Development (Mark Marked)
open FanJointWitness (Cells)
open SourceReportSchedules (Reports Selects)
open FiniteSourceHistory (run initial)
open BindingChoice (binding select)
open GroupedSelfLive (src)

structure Shape where
  side : Bool
  lambda : Tree
  outer : Tree
  operand : Tree
  deriving DecidableEq, Repr

def Shape.siblings (d : Shape) := GroupedSocketBirth.pair d.lambda d.outer
def Shape.parent (d : Shape) : Key := (d.siblings.1,d.operand)
def Shape.key (d : Shape) : Key :=
  (.output (actionOf .dupPos .dupNeg false) (2+d.side.toNat) d.parent.1 d.parent.2,d.siblings.2)

/-- The body front must be the other output of the very same lambda spread.
    The moving positive fan must have crossed the selected operand arm. -/
def shape (k : Key) : Option Shape := do
  let .output a j (.output _ _ l r) n := k.1 | none
  let side ← GroupedResidualPins.commPort a j
  let d : Shape := ⟨side,l,r,n⟩
  guard (k == d.key)
  return d

theorem shape_iff : shape k = some d ↔ k = d.key := by
  constructor
  · intro hit
    unfold shape at hit
    split at hit <;> try contradiction
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp tail
    cases rest
    unfold guard at ok
    split at ok <;> try contradiction
    exact beq_iff_eq.mp (by assumption)
  · rintro rfl
    cases d with
    | mk side l r n => simp only [Shape.key,Shape.parent,Shape.siblings,GroupedSocketBirth.pair,shape,
        GroupedResidualPins.port_iff.mpr ⟨rfl,rfl⟩,bind,Option.bind,beq_self_eq_true,guard,↓reduceIte]; rfl

def split (k : Key) := (shape k).map fun d => (d.side,d.parent)

def decode (g : Net Tag) (k : Key) : Option (Bool × Sockets) := do
  let (side,parent) ← split k
  return (side,← GateOperandFront.decode g parent)

def twins (q : Sockets) : Sockets := ⟨q.positive,q.positive⟩

theorem decode_iff : decode g k = some (b,q) ↔ ∃ d : Shape, k = d.key ∧ d.side = b ∧
    GateOperandFront.decode g d.parent = some q := by
  constructor
  · intro hit
    obtain ⟨⟨side,parent⟩,prior,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨d,sh,eq⟩ := Option.map_eq_some_iff.mp prior
    cases eq
    obtain ⟨_,id_,rest⟩ := Option.bind_eq_some_iff.mp tail
    cases rest
    exact ⟨d,shape_iff.mp sh,rfl,id_⟩
  · rintro ⟨d,rfl,rfl,id_⟩
    simp [decode,split,shape_iff.mpr rfl,id_]

/-- The first factor is the original gate reader. The second factor is an
    existing binder/body reader on the sibling lambda ports. Both use exactly
    the same positive ordered fork, as proved from their actual producers. -/
theorem factors (hit : decode g k = some (b,q)) : ∃ d : Shape, k = d.key ∧ d.side = b ∧
    GateOperandFront.decode g d.parent = some q ∧ GroupedLambdaSockets.fromKey g d.siblings = some (twins q) := by
  obtain ⟨d,eq,side,dec⟩ := decode_iff.mp hit
  refine ⟨d,eq,side,dec,?_⟩
  obtain ⟨u,geo,rfl⟩ := GateOperandFront.decode_iff.mp dec
  obtain ⟨l,r,m,tree,lp,rp,rq⟩ := GateOperandFront.parents (Or.inl rfl) (GateOperandFront.geometry_iff.mp geo).1
  change Tree.output _ 2 d.lambda d.outer = Tree.output _ 2 l r at tree
  cases tree
  exact GroupedSocketBirth.native lp rp rq

/-- In the native COMM RHS, slot `2 + side` reads exactly one negative arm.
    Positive arms retain their order at that same socket on the two copies. -/
theorem crossing (s : Shape) : ∃ rhs, nativeRhs false .dupPos .dupNeg = some rhs ∧
    Readback.mate rhs (.port (2+s.side.toNat) 0) = some (.pin (2+s.side.toNat)) ∧
    ∀ i : Bool, Readback.mate rhs (.port (2+s.side.toNat) (1+i.toNat)) = some (.port i.toNat (1+s.side.toNat)) := by
  obtain ⟨rhs,h,_,p,a,_⟩ := GroupedResidualPins.wiring
    (GroupedResidualPins.port_iff.mpr (show _ ∧ _ from ⟨rfl,rfl⟩) : GroupedResidualPins.commPort
      (actionOf .dupPos .dupNeg false) (2+s.side.toNat) = some s.side)
  exact ⟨rhs,h,p,a⟩

/-- At the saved checkpoint the COMM newborn restricts the parent table to
    the crossed column. Later wires must descend at *both* endpoints from a
    wire in that column. Either checkpoint may have missing endpoints. -/
def compose (s : Marked) (side : Bool) (gate body : Cells) : Cells :=
  EagerBodySources.combine s (fun i _ => gate i side) body

def observe (t : Term) (s u : Marked) (side : Bool) (q : Sockets) : Cells :=
  compose s side (GateOperandSource.observe t s q) (SparseGroupedSource.observe t u (twins q))

def intersect (s : Marked) (gate body : List GateOperandSource.Wire) : List GateOperandSource.Wire :=
  body.filter fun z => (EagerBodySources.parents s z).any gate.contains

def wires (t : Term) (s u : Marked) (side : Bool) (q : Sockets) (i j : Bool) :=
  intersect s (GateOperandSource.wires t s q i side) (SparseGroupedSource.wires t u (twins q) i j)

theorem mem_wires : z ∈ wires t s u side q i j ↔ z ∈ SparseGroupedSource.wires t u (twins q) i j ∧
    ∃ old, EagerBodySources.parents s z = some old ∧ old ∈ GateOperandSource.wires t s q i side := by
  simp [wires,intersect,Option.any_eq_true]

theorem observed (read : observe t s u side q i j = some ws) : ws = wires t s u side q i j := by
  obtain ⟨earlier,old,tail⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨now_,nowAt,last_⟩ := Option.bind_eq_some_iff.mp tail
  cases last_
  rw [(GateOperandSource.observe_some.mp old).2.2,(SparseGroupedSource.observe_some.mp nowAt).2.2]
  rfl

/-- Keep the joint table or a sparse positive wire from these two checkpoints
    on the same script. The source step list and its split are unrestricted. -/
def reports : Reports := fun t g k xs w => ∃ b q pre suf s u, decode g k = some (b,q) ∧
  xs = pre ++ suf ∧ run (initial t) pre = some s ∧ run s suf = some u ∧
  (w = observe t s u b q ∨ ∃ i j, (wires t s u b q i j).isEmpty = false ∧
    w = SparseBindingEvidence.single i j (wires t s u b q i j))

theorem no_decode (off : decode g k = none) : ¬ reports t g k xs w := by
  rintro ⟨_,_,_,_,_,_,id_,_⟩
  simp [off] at id_

theorem report_wire (id_ : decode g k = some (b,q)) (rd : reports t g k xs w) (yes : binding w i j) :
    ∃ pre suf s u, xs = pre ++ suf ∧ run (initial t) pre = some s ∧ run s suf = some u ∧ ∃ z, z ∈ wires t s u b q i j := by
  obtain ⟨_,_,pre,suf,s,u,dec,parts,head,tail,h⟩ := rd
  cases Option.some.inj (dec.symm.trans id_)
  refine ⟨pre,suf,s,u,parts,head,tail,?_⟩
  rcases h with rfl | ⟨r,c,_,rfl⟩
  · obtain ⟨ws,got,full⟩ := (Option.any_eq_true ..).mp yes
    rw [observed got] at full
    exact List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using full)
  · obtain ⟨rfl,rfl,mem⟩ := SparseBindingEvidence.single_binding.mp yes
    exact mem

open GateOperandSource (tickets row operandVar snapshot script)
open GateOperandSchedules (child)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem at_child (A : Placement) (marks : BodyPlacementAudit.expected A = true) :
    decode (compileRoot A src) child = some (false,tickets) := by
  have split_ : split child = some (false,BodyPlacementGap.producer) := by decide +kernel
  simp [decode,split_,GateOperandFront.at_producer A marks]
  rfl

def table (b : Bool) := observe src snapshot snapshot b tickets

theorem exact_cells (b i j : Bool) : table b i j = some (if i = j then [(operandVar i b,row i)] else []) := by
  cases b <;> cases i <;> cases j <;> decide +kernel

/-- The intersection follows the variable through the opening beta at each
    of the four gates. Its full mark changes, while its saved ancestor is the
    actual operand variable of the chosen column. -/
theorem after_open (b i j : Bool) : observe src snapshot GroupedResidualSource.snapshot b tickets i j =
    some (if i = j then [(GroupedResidualSource.captured b i,row i)] else []) := by
  cases b <;> cases i <;> cases j <;> decide +kernel

theorem raw_ann (id_ : decode g k = some (b,tickets)) : Selects reports src g k true := by
  refine ⟨script,table b,⟨b,tickets,script,[],snapshot,snapshot,id_,by simp,SparseGroupedSource.ran,rfl,Or.inl rfl⟩,?_⟩
  cases b <;> decide +kernel

private def straight (s : Marked) := (SparseGroupedSource.wires src s (twins tickets) false true).isEmpty &&
  (SparseGroupedSource.wires src s (twins tickets) true false).isEmpty

private theorem all_bodies : FiniteSourceHistory.check straight 9 (initial src) = true := by decide +kernel

/-- Every legal continuation is covered by the terminating source-tree check.
    The current lambda bodies alone rule out cross-row bindings. This includes
    wires from partly exposed groups at either of the two checkpoints. -/
theorem diagonal (id_ : decode g k = some (b,tickets)) (rd : reports src g k xs w) (hit : binding w i j) : i = j := by
  obtain ⟨pre,suf,s,u,_,head,tail,z,mem⟩ := report_wire id_ rd hit
  have end_ : run (initial src) (pre++suf) = some u := by simp [FiniteSourceHistory.run_append,head,tail]
  have empty := Bool.and_eq_true_iff.mp (FiniteSourceHistory.check_sound all_bodies (FiniteSourceHistory.reach_of_run end_))
  have current := (mem_wires.mp mem).1
  cases i <;> cases j <;> first | rfl | simp [List.isEmpty_iff.mp empty.1] at current | simp [List.isEmpty_iff.mp empty.2] at current

theorem no_off (id_ : decode g k = some (b,tickets)) : ¬ PositiveReportSupport.OffDiagonal reports src g k := by
  rintro ⟨_,_,rd,_,_,ne,yes⟩
  exact ne (diagonal id_ rd yes)

theorem confirmed_ann (id_ : decode g k = some (b,tickets)) : Selects (PositiveReportSupport.confirmed reports) src g k true :=
  PositiveReportSupport.ann_iff.mpr ⟨raw_ann id_,no_off id_⟩

end S8S10.PortOrigin.GateChildOrigin
