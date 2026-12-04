import S8S10.GateChildOrigin
import S8S10.OperandForkSeparation

namespace S8S10.PortOrigin.CopiedGateSource

open Source (Addr binderAt)
open Development (Mark Marked)
open GroupedLambdaSockets (Sockets)
open FiniteSourceHistory (run initial)
open FanJointWitness (Cells)
open SourceReportSchedules (Reports Selects)
open BindingChoice (binding select)
open ProducerBindingTransport (Key)

abbrev Ports := Bool × Sockets × Sockets
abbrev Decoder := Net Tag → Key → Option Ports

/-- At the first checkpoint the selected column belongs to the old application.
    At the second the negative tickets belong to its copy. Both observations
    use the actual operand and the lexical binder in their respective terms. -/
def observe (t : Term) (s u : Marked) (d : Ports) : Cells :=
  GateChildOrigin.compose s d.1 (GateOperandSource.observe t s d.2.1) (GateOperandSource.observe t u d.2.2)

def wires (t : Term) (s u : Marked) (d : Ports) (i j : Bool) : List GateOperandSource.Wire :=
  GateChildOrigin.intersect s (GateOperandSource.wires t s d.2.1 i d.1) (GateOperandSource.wires t u d.2.2 i j)

theorem mem_wires : z ∈ wires t s u d i j ↔ z ∈ GateOperandSource.wires t u d.2.2 i j ∧
    ∃ old, EagerBodySources.parents s z = some old ∧ old ∈ GateOperandSource.wires t s d.2.1 i d.1 := by
  simp [wires,GateChildOrigin.intersect,Option.any_eq_true]

theorem observed (found : observe t s u d i j = some ws) : ws = wires t s u d i j := by
  obtain ⟨prior,atOld,tail⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨now_,atNew,last_⟩ := Option.bind_eq_some_iff.mp tail
  cases last_
  rw [(GateOperandSource.observe_some.mp atOld).2.2,(GateOperandSource.observe_some.mp atNew).2.2]
  rfl

theorem exposed_iff : (observe t s u d i j).isSome = true ↔
    GateOperandSource.HasEndpoints t s d.2.1 i d.1 ∧ GateOperandSource.HasEndpoints t u d.2.2 i j := by
  have test (v : Marked) (k : Sockets) (r c) : GateOperandSource.HasEndpoints t v k r c ↔
      (GateOperandSource.observe t v k r c).isSome = true := by
    rw [GateOperandSource.hasEndpoints_iff]
    cases p : SparseGroupedSource.exposed t v (k.positive.get r) <;> cases n : GateOperandSource.appExposed t v (k.negative.get c) <;>
      simp [GateOperandSource.observe,p,n]
  rw [test,test]
  cases p : GateOperandSource.observe t s d.2.1 i d.1 <;> cases q : GateOperandSource.observe t u d.2.2 i j <;>
    simp [observe,GateChildOrigin.compose,EagerBodySources.combine,EagerBodySources.intersect,p,q]

def reports (decode : Decoder) : Reports := fun t g k xs w => ∃ d pre suf s u,
  decode g k = some d ∧ xs = pre ++ suf ∧ run (initial t) pre = some s ∧ run s suf = some u ∧
  (w = observe t s u d ∨ ∃ i j, (wires t s u d i j).isEmpty = false ∧ w = SparseBindingEvidence.single i j (wires t s u d i j))

variable {decode : Decoder}

theorem no_decode (off : decode g k = none) : ¬ reports decode t g k ps w := by
  rintro ⟨_,_,_,_,_,hit,_⟩
  simp [off] at hit

/-- Every occupied cell, including a positive cell in an incomplete group,
    comes from these two checkpoints on a single legal reduction. -/
theorem report_wire (id_ : decode g k = some d) (rd : reports decode t g k xs w) (yes : binding w i j) :
    ∃ pre suf s u, xs = pre ++ suf ∧ run (initial t) pre = some s ∧ run s suf = some u ∧ ∃ z, z ∈ wires t s u d i j := by
  obtain ⟨_,pre,suf,s,u,dec,parts,head,tail,h⟩ := rd
  cases Option.some.inj (dec.symm.trans id_)
  refine ⟨pre,suf,s,u,parts,head,tail,?_⟩
  rcases h with rfl | ⟨r,c,_,rfl⟩
  · obtain ⟨ws,got,full⟩ := (Option.any_eq_true ..).mp yes
    rw [observed got] at full
    exact List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using full)
  · obtain ⟨rfl,rfl,mem⟩ := SparseBindingEvidence.single_binding.mp yes
    exact mem

theorem separated (id_ : decode g k = some d) (off : SparseForkSeparation.separated t d.2.2 i j = true)
    (rd : reports decode t g k ps w) : ¬ binding w i j := by
  intro hit
  obtain ⟨pre,suf,s,u,_,head,tail,z,mem⟩ := report_wire id_ rd hit
  have finish : run (initial t) (pre++suf) = some u := by simp [FiniteSourceHistory.run_append,head,tail]
  obtain ⟨p,hp,n,hn,ok⟩ := OperandForkSeparation.necessary finish (mem_wires.mp mem).1
  exact (SparseForkSeparation.clash_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp off p hp) n hn)) ok

open GroupedSelfLive (src)
open GateOperandSource (operandVar row snapshot script gateMark)

def current (side : Bool) : Sockets :=
  ⟨GateOperandSource.tickets.positive,⟨[gateMark false side],[gateMark true side]⟩⟩

def examplePorts (b : Bool) : Ports := (b,GateOperandSource.tickets,current b)
def table (b : Bool) := observe src snapshot snapshot (examplePorts b)

set_option maxRecDepth 100000

/-- After exactly two source betas each copied gate has one operand in each
    outer lambda, and only the corresponding row binds it. -/
theorem exact_cells (b i j : Bool) : table b i j = some (if i = j then [(operandVar i b,row i)] else []) := by
  cases b <;> cases i <;> cases j <;> decide +kernel

/-- Opening either column leaves a complete diagonal for the untouched copy.
    Opening the selected copy removes the physical source endpoint altogether. -/
theorem after_open (side opened i j : Bool) : observe src snapshot (GateOperandSource.afterColumn opened) (examplePorts side) i j =
    (if side = opened then none else some (if i = j then [(operandVar i side,row i)] else [])) := by
  cases side <;> cases opened <;> cases i <;> cases j <;> decide +kernel

theorem incompatible (b i j : Bool) (ne : i ≠ j) : SparseForkSeparation.separated src (current b) i j = true := by
  cases b <;> cases i <;> cases j <;> first | contradiction | decide +kernel

theorem raw_ann (id_ : decode g k = some (examplePorts b)) : Selects (reports decode) src g k true := by
  refine ⟨script,table b,⟨_,script,[],snapshot,snapshot,id_,by simp,SparseGroupedSource.ran,rfl,Or.inl rfl⟩,?_⟩
  cases b <;> decide +kernel

/-- The distinct original outer uses exclude every off-diagonal wire on
    every finite source history. No history enumeration or bound is needed. -/
theorem no_off (id_ : decode g k = some (examplePorts b)) : ¬ PositiveReportSupport.OffDiagonal (reports decode) src g k := by
  rintro ⟨_,_,rd,i,j,ne,hit⟩
  exact separated id_ (incompatible b i j ne) rd hit

theorem confirmed_ann (id_ : decode g k = some (examplePorts b)) :
    Selects (PositiveReportSupport.confirmed (reports decode)) src g k true :=
  PositiveReportSupport.ann_iff.mpr ⟨raw_ann id_,no_off id_⟩

end S8S10.PortOrigin.CopiedGateSource
