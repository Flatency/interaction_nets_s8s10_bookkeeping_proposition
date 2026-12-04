import S8S10.LampingPinHistories
import S8S10.LampingJoinedPorts
import S8S10.LampingProducerPorts
import S8S10.ReferenceExamples

namespace S8S10.PortOrigin.IdentityLampingPinHistories

open Source (Addr idTerm)
open LampingPinHistories (snapshot probe)
open FiniteSourceHistory (initial step)

def source : Term := .app ReferenceExamples.dupTerm idTerm
def placement : Placement := fun p => p.isEmpty
private def moves : List Trace.Move := [⟨2,1,.lam,.app⟩,⟨5,4,.lam,.dupNeg⟩]
def contact := Trace.runScript (refInit placement source) moves
def name := (ProducerBindingTransport.key contact 8 9).get (by decide +kernel)
def afterBeta := (step (initial source) []).get (by decide)

theorem reached (o : Oracle) : Schedule.Steps (RefStep o) 2 (refInit placement source) contact ∧
    HistoryOracle.LiveFan contact 8 9 ∧ ProducerBindingTransport.key contact 8 9 = some name :=
  ⟨Trace.script_reachable o _ moves (by decide +kernel),by decide +kernel,(Option.some_get _).symm⟩

private def arm (i : Bool) : Branch := if i then .arg else .fn
private def parents (i : Bool) : (Addr × Addr) × (Addr × Addr) :=
  let use := [.fn,.body,arm i]
  ((use,[.arg]),(use,[.arg,.body]))

private def expected (i j : Bool) (v b : Addr) :=
  if i = j ∧ v = [arm i,.body] ∧ b = [arm i] then some (parents i) else none

private def positions := FiniteSourceHistory.addresses (initial afterBeta.erase)
private theorem checks : [false,true].all (fun i => [false,true].all (fun j => positions.all (fun v =>
    positions.all (fun b => probe placement source name [] [] i j v b == expected i j v b)))) = true := by decide +kernel

/-- Both fronts recover the root substitution, and only the diagonal
    preserves the variable's binding to the identity in that copy. -/
theorem wires (i j : Bool) (v b : Addr) : probe placement source name [] [] i j v b = expected i j v b := by
  by_cases valid : v ∈ positions ∧ b ∈ positions
  · have bit (x : Bool) : x ∈ [false,true] := by cases x <;> simp
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp checks i (bit i)) j (bit j)) v valid.1) b valid.2)
  · have miss : ¬ (i = j ∧ v = [arm i,.body] ∧ b = [arm i]) := by
      rintro ⟨_,rfl,rfl⟩
      apply valid
      cases i <;> decide
    rw [expected,if_neg miss]
    cases hit : probe placement source name [] [] i j v b with
    | none => rfl
    | some pair =>
      have left : snapshot placement source name.1 .dupPos = some afterBeta := by decide +kernel
      exact (valid (LampingPinHistories.probe_positions left (xs := []) rfl hit)).elim

theorem ann :
    LampingPinHistories.cut placement source name.1 .dupPos = some [] ∧
    LampingPinHistories.cut placement source name.2 .dupNeg = some [] ∧
    LampingNamedWindow.query placement source name = some true ∧
    ∀ d, PreservesBinding (fun i j => ∃ v b, (probe placement source name [] [] i j v b).isSome = true) d ↔ d = true := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have diag (i j : Bool) : (∃ v b, (probe placement source name [] [] i j v b).isSome = true) ↔ i = j := by
    simp only [wires,expected]
    constructor
    · rintro ⟨v,b,h⟩
      split at h <;> simp_all
    · rintro rfl
      exact ⟨[arm i,.body],[arm i],by simp⟩
  intro d
  cases d <;> simp [PreservesBinding,diag,Patch.supports_ann,Patch.supports_comm]

/-- The independent lambda-binder and lambda-body producers also resolve
    the off-diagonal cells. Their empty lists rule out the crossed wires. -/
theorem producer_table (pre : Schedule.Steps (RefStep o) k (refInit placement source) r)
    (hit : ProducerBindingTransport.key r p n = some name) (i j : Bool) :
    LampingProducerPorts.table r p n (initial source) i j =
      some (if i = j then [([arm i,.body],[arm i])] else []) := by
  obtain ⟨past,_,key⟩ := reached o
  rw [LampingProducerPorts.same_table pre past ⟨name,hit,key⟩]
  cases i <;> cases j <;> decide +kernel

/-- At exposure the two copies each supply their own variable and binder.
    The additional root beta in I I removes the entire function copy. -/
theorem joined_at_and_after (pre : Schedule.Steps (RefStep o) k (refInit placement source) r)
    (hit : ProducerBindingTransport.key r p n = some name) (i j : Bool) :
    LampingJoinedPorts.atNative r p n (initial source) [] [] i j =
      some (if i = j then [([arm i,.body],[arm i])] else []) ∧
    LampingJoinedPorts.atNative r p n (initial source) [[]] [[]] i j =
      some (if i && j then [([.body],[])] else []) := by
  rw [LampingJoinedPorts.at_named pre hit,LampingJoinedPorts.at_named pre hit]
  cases i <;> cases j <;> decide +kernel

theorem joined_choice (pre : Schedule.Steps (RefStep o) k (refInit placement source) r)
    (hit : ProducerBindingTransport.key r p n = some name) :
    BindingChoice.select (LampingJoinedPorts.atNative r p n (initial source) [] []) = some true ∧
    BindingChoice.select (LampingJoinedPorts.atNative r p n (initial source) [[]] [[]]) = none := by
  rw [funext fun i => funext fun j => (joined_at_and_after pre hit i j).1,
    funext fun i => funext fun j => (joined_at_and_after pre hit i j).2]
  decide +kernel

theorem exposure_reference :
    LampingJoinedPorts.ReadsAt (.nil (LampingProjection.encode source)) (compileRoot placement source) (initial source) name
      (fun i j => some (if i = j then [([arm i,.body],[arm i])] else [])) := by
  let beta : Lamping.Lambda.BetaAt (LampingProjection.encode source) [] (LampingProjection.encode afterBeta.erase) :=
    ⟨_,_,rfl,rfl⟩
  have found : LampingJoinedPorts.events (compileRoot placement source) (initial source) name =
      some (([],afterBeta),([],afterBeta)) := by decide +kernel
  let tail := Lamping.Lambda.ParallelStep.empty (LampingProjection.encode afterBeta.erase)
  have closed : source.Closed := by simp [source,ReferenceExamples.dupTerm,idTerm,Term.Closed,Term.Scoped]
  have read := LampingJoinedPorts.initial_singletons closed found beta beta (by decide +kernel) (by decide +kernel) tail tail
  have eq (i j : Bool) : LampingJoinedPorts.table (compileRoot placement source) (initial source) name [] [] i j =
      some (if i = j then [([arm i,.body],[arm i])] else []) := by cases i <;> cases j <;> decide +kernel
  exact (funext fun i => funext (eq i)) ▸ read

end S8S10.PortOrigin.IdentityLampingPinHistories
