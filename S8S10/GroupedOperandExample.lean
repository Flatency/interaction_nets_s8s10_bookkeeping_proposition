import S8S10.ForkChildSearch
import S8S10.OperandRequestHistory
import S8S10.OperandLexicalWindow

namespace S8S10.PortOrigin.GroupedOperandExample

open FrontCopyFanHistory (compareRequests)
open PropagatedSocket (Socket socket wires)
open Source (Addr)
open Schedule (Steps)

/-- The outer lambda substitutes the same duplicator at three leaves. -/
def source := Term.app ForkChildWindow.triple ReferenceExamples.dupTerm

def state := Nat.repeat (ReferenceDriver.tick compareRequests) 11 (refInit allLAPP source)

/-- These handles name this one prefix. The portable source coordinates
    are the function/argument child in D, and the use groups in T. -/
def pos (operand : Bool) : Nat := if operand then 37 else 36
def neg (operand : Bool) : Nat := if operand then 26 else 27
def child (operand : Bool) : Branch := if operand then .arg else .fn

def uses (b : Bool) : List Addr := if b then [[.fn,.arg],[.arg]] else [[.fn,.fn]]

def port (operand b : Bool) : Socket :=
  ⟨[[.arg,.body,child operand]],(uses b).map fun x => [.fn,.body] ++ x⟩

def bindings (operand b : Bool) : List PropagatedSocket.Wire :=
  (uses b).map fun x => (x ++ [.body,child operand], x)

def before := FiniteSourceHistory.initial source
def afterBeta := (FiniteSourceHistory.step before []).get (by decide)

theorem closed : source.Closed := by
  simp [source,ForkChildWindow.triple,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

theorem reached : Steps (RefStep compareRequests) 11 (refInit allLAPP source) state := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 11 (refInit allLAPP source)
  obtain ⟨fs,tr,len⟩ := pre.labels
  have h : state.past = fs.reverse ++ [] := FixedReference.past_of_trace tr
  have actual : state.past.length = 11 := by decide +kernel
  have size := congrArg List.length h
  simp only [List.length_append,List.length_nil,Nat.add_zero,List.length_reverse,actual] at size
  exact size ▸ tr.steps

theorem active (operand : Bool) : HistoryOracle.LiveFan state (pos operand) (neg operand) := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  cases operand <;> decide +kernel

theorem anchor (operand : Bool) : OperandRequestHistory.anchor state (pos operand) (neg operand) = some [] := by
  cases operand <;> decide +kernel

theorem ports (operand b : Bool) :
    socket state (pos operand) .dupPos b = some (port operand b) ∧
    socket state (neg operand) .dupNeg b = some (port operand b) := by
  cases operand <;> cases b <;> decide +kernel

/-- The second branch names two distinct variables in T's body. -/
theorem group_size : (uses false).length = 1 ∧ (uses true).length = 2 := by decide

theorem old_miss (operand : Bool) :
    OperandLexicalWindow.valid [] state (pos operand) (neg operand) = false := by
  cases operand <;> decide +kernel

/-- The earlier source queries and their unbounded dynamic source search
    also have no witness here. This is independent of their observers. -/
theorem earlier_miss (v : PublicPrefixReplay.Observers) (operand : Bool) :
    ForkChildSearch.base v state (pos operand) (neg operand) = none ∧
    FanBindingSearch.support state (pos operand) (neg operand) = none := by
  let fixed : PublicPrefixReplay.Observers := ⟨HistoryOracle.witness,fun _ => ⟨[],[]⟩,fun _ => ⟨[],[],[]⟩⟩
  have old := PublicPrefixReplay.base_eq (p := pos operand) (n := neg operand) v fixed closed reached
  constructor
  · rw [ForkChildSearch.base,old]
    cases operand <;> decide +kernel
  · have comm : DynamicBinderMeeting.locate state (pos operand) (neg operand) = none := by
      cases operand <;> decide +kernel
    have ann : FrozenFanContact.locate state (pos operand) (neg operand) = none := by
      cases operand <;> decide +kernel
    cases hit : FanBindingSearch.support state (pos operand) (neg operand) with
    | none => rfl
    | some b =>
      obtain ⟨script,witness⟩ := FanBindingSearch.support_iff.mp hit
      cases b <;> simp [FanBindingSearch.Witness,DynamicBinderMeeting.query,FrozenFanContact.query,comm,ann] at witness

/-- In the previous public lookup the singleton operand branch, every
    bounded search and the unrestricted source search all missed. -/
theorem old_lookup (v : PublicPrefixReplay.Observers) (operand : Bool) :
    let p := pos operand
    let n := neg operand
    ((OperandRequestHistory.anchor state p n).bind fun cut =>
      if OperandLexicalWindow.valid cut state p n then PropagatedSocket.query cut state p n else none) = none ∧
    (∀ budget, SourcePrefixReplay.bounded (ForkChildSearch.base v) budget state p n = none) ∧
    SourcePrefixReplay.semantic (ForkChildSearch.base v) state p n = none := by
  dsimp only
  obtain ⟨base,support⟩ := earlier_miss v operand
  refine ⟨by simp [anchor,old_miss],?_,by simp [SourcePrefixReplay.semantic,base,support]⟩
  intro budget
  cases h : FanBindingSearch.answer state (pos operand) (neg operand) budget with
  | none => simp [SourcePrefixReplay.bounded,base,h]
  | some b =>
    obtain ⟨ms,_,hit⟩ := FanBindingSearch.answer_iff.mp h
    have found := FanBindingSearch.support_iff.mpr ⟨ms,hit⟩
    simp [support] at found

/-- Every matching use contributes its own variable-to-lambda wire.
    The second diagonal cell has two different binder addresses. -/
theorem table (operand i j : Bool) : PropagatedSocket.table state before afterBeta
    (pos operand) (neg operand) i j = some (if i = j then bindings operand i else []) := by
  unfold PropagatedSocket.table
  rw [(ports operand i).1,(ports operand j).2]
  cases operand <;> cases i <;> cases j <;> decide +kernel

end S8S10.PortOrigin.GroupedOperandExample
