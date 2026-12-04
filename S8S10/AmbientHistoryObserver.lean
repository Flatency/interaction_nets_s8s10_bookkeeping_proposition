import S8S10.AmbientHistoryRead
import S8S10.AmbientCopySpec

namespace S8S10.PortOrigin.AmbientHistoryRead

/-- Try ordinary syntax at the bare root, then follow retained requests and
    enclosing lambda histories if ordinary syntax is blocked. -/
def denotes (r : RefState) : Term → Prop :=
  RetainedRoot.atRoot (graphOf r.net) (fun v => ∃ depth, atFuel r depth = some v)

theorem root_agreement (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    denotes r v ↔ AmbientCopySpec.physical (graphOf (FrontCopyReplay.decode r)) v := by
  change RetainedRoot.atRoot (graphOf r.net) _ _ ↔
    RetainedRoot.atRoot (graphOf (GroupedRequestMachine.erase (FrontCopyReplay.decode r))) _ _
  rw [show GroupedRequestMachine.erase (FrontCopyReplay.decode r) = r.net from GroupedRequestMachine.erase_decorate ..]
  cases found : Readback.graphRoot? (graphOf r.net) <;>
    simp only [RetainedRoot.atRoot,found,AmbientCopyObservation.observation,agreement ct pre]

/-- Increasing fuel preserves completed traversals even for arbitrary supplied
    histories, stacks and environments. -/
theorem fuel_mono (seen : read r k env ambient st sink = some t) (more : k ≤ m) :
    read r m env ambient st sink = some t := by
  induction k generalizing m env ambient st sink t with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have le := Nat.le_of_succ_le_succ more
    cases how : Readback.view r.net sink <;> simp only [read,how] at seen ⊢
    case binder => exact seen
    case abstraction =>
      obtain ⟨b,ok,last⟩ := Option.bind_eq_some_iff.mp seen
      exact Option.bind_eq_some_iff.mpr ⟨b,ih ok le,last⟩
    case application =>
      obtain ⟨l,fn,rest⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨v,arg,last⟩ := Option.bind_eq_some_iff.mp rest
      simpa [ih fn le,ih arg le] using Option.some.inj last
    case follow out =>
      cases out with
      | pin => contradiction
      | port n s => cases s with
        | succ => contradiction
        | zero =>
          obtain ⟨q,found,ok⟩ := Option.bind_eq_some_iff.mp seen
          exact Option.bind_eq_some_iff.mpr ⟨q,found,ih ok le⟩
    case stuck =>
      split at seen <;> try contradiction
      next n eq =>
        obtain ⟨_,tag,rest⟩ := Option.bind_eq_some_iff.mp seen
        obtain ⟨q,found,rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨⟨b,tails⟩,popped,ok⟩ := Option.bind_eq_some_iff.mp rest
        exact Option.bind_eq_some_iff.mpr ⟨_,tag,Option.bind_eq_some_iff.mpr ⟨q,found,
          Option.bind_eq_some_iff.mpr ⟨(b,tails),popped,ih ok le⟩⟩⟩

theorem monotone (hit : atFuel r k = some t) (more : k ≤ m) : atFuel r m = some t :=
  fuel_mono hit more

theorem unique (left : denotes r v) (right : denotes r w) : v = w := by
  unfold denotes RetainedRoot.atRoot at left right
  split at left <;> rename_i eqn <;> rw [eqn] at right
  · exact left.symm.trans right
  · obtain ⟨k,seen⟩ := left
    obtain ⟨m,also⟩ := right
    exact Option.some.inj ((monotone seen (Nat.le_max_left k m)).symm.trans (monotone also (Nat.le_max_right k m)))

def reference : ReferenceObservation := ⟨denotes,unique⟩

theorem observer_agreement : FrontCopyObserverSpec.Agreement AmbientCopySpec.physical reference :=
  fun ct pre _ _ => (root_agreement ct pre).symm

end S8S10.PortOrigin.AmbientHistoryRead
