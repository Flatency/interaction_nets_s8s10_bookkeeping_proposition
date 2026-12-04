import S8S10.GroupedOperandRun
import S8S10.ReplicaContact
import S8S10.ReplicaBinding
import S8S10.ReplicaForkSearch

namespace S8S10.PortOrigin.ReplicaContactExample

open Source (Addr)
open ForkChildReference (Fork)
open Compiler.CompiledForks (rootLookup)
open CompilerForkPath (arm)
open GroupedOperandExample (source afterBeta closed)
open FrontCopyFanHistory (compareRequests)

def site : ReplicaContact.Site :=
  ⟨[.arg],⟨[.fn],[.fn,.body,.fn,.arg]⟩,⟨[.fn],[.fn,.body,.arg]⟩,
    ⟨[.arg],[.arg,.body,.arg]⟩,true⟩

/-- The same pair is already live before the two independent operand
    annihilations, and remains live after both. -/
def state (late : Bool) := if late then GroupedOperandRun.afterOperands else GroupedOperandExample.state

theorem reached (late : Bool) : ∃ k, Schedule.Steps (RefStep compareRequests) k (refInit allLAPP source) (state late) := by
  cases late
  · exact ⟨_,GroupedOperandExample.reached⟩
  · exact ReferenceDriver.repeat_prefix compareRequests 13 _

theorem exposure (late : Bool) : HistoryOracle.LiveFan (state late) 22 35 ∧
    ReplicaContact.locate (state late) 22 35 = some site := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  cases late <;> decide +kernel

private def forkAt (id : Nat) (h : (rootLookup allLAPP source id).isSome) : Fork :=
  ⟨id,(rootLookup allLAPP source id).get h⟩

def parent : Fork := forkAt 5 (by decide)
def child : Fork := forkAt 6 (by decide)
def inner : Fork := forkAt 9 (by decide)

theorem forks (late : Bool) :
    ReplicaForkSearch.lookup (state late) site.parent.owner site.parent.divider = some parent ∧
    ReplicaForkSearch.lookup (state late) site.child.owner site.child.divider = some child ∧
    ReplicaForkSearch.lookup (state late) site.inner.owner site.inner.divider = some inner ∧
    ReplicaForkSearch.edge (state late) parent site.branch child = true := by
  obtain ⟨_,pre⟩ := reached late
  refine ⟨(ReplicaForkSearch.lookup_iff closed pre).mpr ?_,(ReplicaForkSearch.lookup_iff closed pre).mpr ?_,
    (ReplicaForkSearch.lookup_iff closed pre).mpr ?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · cases late <;> decide +kernel

def copyUse (b : Bool) : Addr := if b then [.arg] else [.fn,.arg]
def innerUse (b : Bool) : Addr := [if b then .arg else .fn]

/-- The first coordinate is a variable address in (D D) D; its binder
    is the lambda at the selected one of T's last two substitution sites. -/
def binding (i j : Bool) : ReplicaBinding.Wire :=
  (copyUse i ++ .body :: innerUse j,copyUse i)

def table (branch : Bool) :=
  ReplicaBinding.probe afterBeta [] [] (arm child.origin) (arm parent.origin branch) (arm inner.origin)

theorem root_beta : FiniteSourceHistory.step (FiniteSourceHistory.initial source) [] = some afterBeta :=
  (Option.some_get _).symm

/-- Actual source wires distinguish every cell and exclude every variable
    belonging to the opposite replica, in the very same beta successor. -/
theorem bindings :
    (∀ i j, table site.branch i j = some [binding i j]) ∧ BindingChoice.select (table site.branch) = some false ∧
    (∀ i j, table (!site.branch) i j = some []) ∧
    ∀ i j k l, binding i j = binding k l ↔ i = k ∧ j = l := by
  have edge : CompilerForkPath.edge (compileRoot allLAPP source) (rootLookup allLAPP source)
      parent.inputId site.branch child.inputId = true := by decide +kernel
  obtain ⟨_,pre⟩ := reached false
  obtain ⟨pl,cl,il,_⟩ := forks false
  obtain ⟨u,fire,cells,choice,empty⟩ := ReplicaBinding.compiled_edge
    (ReplicaForkSearch.lookup_sound closed pre pl).1
    (ReplicaForkSearch.lookup_sound closed pre cl).1
    (ReplicaForkSearch.lookup_sound closed pre il).1
    (cut := []) (owner := []) (actual := ReferenceExamples.dupTerm) edge rfl rfl rfl
  obtain rfl := Option.some.inj (fire.symm.trans root_beta)
  refine ⟨fun i j => (cells i j).trans ?_,choice,empty,?_⟩
  · cases i <;> cases j <;> rfl
  · intro i j k l
    cases i <;> cases j <;> cases k <;> cases l <;> decide

end S8S10.PortOrigin.ReplicaContactExample
