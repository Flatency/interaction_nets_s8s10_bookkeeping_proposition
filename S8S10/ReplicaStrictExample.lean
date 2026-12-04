import S8S10.ExtendedReplicaFrontier
import S8S10.ReplicaSourceMachine

namespace S8S10.PortOrigin.ReplicaStrictExample

open GroupedOperandExample (source)
open ReplicaContactExample (copyUse innerUse)
open ReplicaPublicExample (atStep)
open FrontCopyFanHistory (compareRequests)
open ReferenceExamples (dupTerm omega)
open Development (Mark)

private abbrev seed := refInit allLAPP source

/-- The row identifies which occurrence of the parameter of T received
    this copy of D. Both cells in a row point to its own lambda. -/
def useSite (i : Bool) : Source.Addr := [.fn,.body] ++ copyUse i
def binder (i : Bool) : Mark := ⟨[.arg],[useSite i]⟩
def occurrence (i j : Bool) : Mark := ⟨[.arg,.body] ++ innerUse j,[useSite i]⟩
def table : FanJointWitness.Cells := fun i j => some [(occurrence i j,binder i)]

theorem report : ReplicaSourceTable.report (atStep 13) 22 35 = some table := by
  let rows := (ReplicaSourceTable.report (atStep 13) 22 35).get (by decide +kernel)
  have cells : rows = table := by
    funext i j
    cases i <;> cases j <;> decide +kernel
  exact (Option.some_get _).symm.trans (congrArg some cells)

/-- Every reported variable and its lambda share the same copy history.
    The two dynamic binders have one static source address and unequal marks. -/
theorem marks :
    (∀ i j, ((ReplicaSourceTable.report (atStep 13) 22 35).bind fun rows => rows i j) =
      some [(occurrence i j,binder i)]) ∧
    (binder false).origin = (binder true).origin ∧ binder false ≠ binder true ∧
    ∀ i j, (occurrence i j).copies = (binder i).copies := by
  refine ⟨fun i j => ?_,rfl,by decide,fun _ _ => rfl⟩
  rw [report]; rfl

def frame := frameOf compareRequests (atStep 13) 22 35 .dupPos .dupNeg

private theorem native : RefFire compareRequests (atStep 13) frame (atStep 14) := by
  let m : Trace.Move := ⟨22,35,.dupPos,.dupNeg⟩
  have enabled : m ∈ First.moves (atStep 13).net := by decide +kernel
  exact NativeCoverageTree.next_fire enabled

theorem crosses : ReplicaSourceMachine.Fires source (atStep 13) frame (atStep 14) := by
  obtain ⟨read,choice,_⟩ := ReplicaSourceMachine.at_replica (t := source) (by decide +kernel) report
  apply SourceTableSemantics.of_justified native
  intro b bit
  have actual : frame.action.pairing = some false := by decide +kernel
  have eq := Option.some.inj (actual.symm.trans bit)
  exact ⟨[],table,read,choice.trans (congrArg some eq)⟩

set_option maxRecDepth 20000 in
theorem fourteen : Schedule.Trace (ReplicaSourceMachine.Fires source) (atStep 14).past.reverse seed (atStep 14) := by
  have run := (ReplicaSourceMachine.prior_trace ExtendedReplicaFrontier.thirteen).append
    (.cons crosses .nil)
  have past : (atStep 14).past = frame :: (atStep 13).past := by rfl
  simpa only [past,List.reverse_cons] using run

/-- The only actual contraction in T D produces (D D) D. Its only
    subsequent contraction reproduces the same term. -/
private theorem first_beta (h : Term.Beta source t) : t = .app omega dupTerm := by
  cases h with
  | contract => rfl
  | fn h => exact ((Term.normal_iff_no_beta _).mp (by decide) _ h).elim
  | arg h => exact ((Term.normal_iff_no_beta _).mp (by decide) _ h).elim

private theorem loop_beta (h : Term.Beta (.app omega dupTerm) t) : t = .app omega dupTerm := by
  cases h with
  | fn h => exact congrArg (fun f => Term.app f dupTerm) (SourceHistoryContext.omega_beta h)
  | arg h => exact ((Term.normal_iff_no_beta _).mp (by decide) _ h).elim

private theorem reducts (h : Term.Reduces t u) (start : t = source ∨ t = .app omega dupTerm) :
    u = source ∨ u = .app omega dupTerm := by
  induction h with
  | refl => exact start
  | step h _ ih =>
    apply ih; right
    rcases start with rfl | rfl
    · exact first_beta h
    · exact loop_beta h

theorem no_normal_form (v : Term) : ¬ source.NormalFormOf v := by
  rintro ⟨path,normal⟩
  rcases reducts path (Or.inl rfl) with rfl | rfl
  · contradiction
  · contradiction

/-- The missing replica affects every cofinal horizon that includes its
    fourteenth firing, at every possible source-search budget. -/
theorem prior_gap (h budget : Nat) (deep : 14 ≤ h) :
    ReplicaSourceMachine.priorSearch.checkpoint allLAPP source h budget = false := by
  have ct := GroupedOperandExample.closed
  have native := ((SourceTableSemantics.explained_iff ExtendedSourceMachine.compatible ct
    (.nil (s := seed))).mp ExtendedReplicaFrontier.thirteen).1
  have len : (atStep 13).past.reverse.length = 13 := by decide +kernel
  exact ReplicaSourceMachine.priorSearch.reject_of_gap ExtendedSourceMachine.compatible ct native
    (ReplicaContactExample.exposure true).1
    (fun ⟨xs,rows,read,_⟩ => ExtendedReplicaFrontier.no_read xs rows read) (by omega) budget

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checked_fourteen : ReplicaSourceMachine.search.check 0 (atStep 14).past.reverse = true := by
  decide +kernel

end S8S10.PortOrigin.ReplicaStrictExample
