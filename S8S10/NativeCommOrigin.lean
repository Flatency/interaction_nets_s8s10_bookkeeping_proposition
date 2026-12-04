import S8S10.NativeBirthOrigin

namespace S8S10.PortOrigin.NativeCommOrigin

open Lineage (Input Label Request copied history inserted)

private def patch := (nativeRhs false .dupPos .dupNeg).getD default

/-- Each row copies the negative label using its positive branch mark. Each
    column propagates the positive request in physical branch order. -/
theorem offspring {I : Input} (step : RefFire o r f u)
    (comm : f.action = actionOf .dupPos .dupNeg false)
    (hp : ((history I r.past).lookup f.positiveId).bind Label.request = some q)
    (hn : (history I r.past).lookup f.negativeId = some obj) (i : Bool) :
    (history I u.past).lookup (f.before.nextId + i.toNat) =
      some (copied (q.branch i) obj) ∧
    (history I u.past).lookup (f.before.nextId + (2 + i.toNat)) =
      some (.front q none) := by
  have selected :
      nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative = some patch := by
    rw [comm]
    rfl
  have decode (k : Nat) : Lineage.newborn (history I r.past) f patch k =
      Lineage.spreadLabel patch true .dupNeg q (some obj) k := by
    simp [Lineage.newborn, comm, actionOf, hp, hn]
  constructor
  · apply Lineage.Square.birth_lookup_some step selected (t := .dupNeg) (by cases i <;> decide)
    rw [decode]
    cases i <;> rfl
  · apply Lineage.Square.birth_lookup_some step selected (t := .dupPos) (by cases i <;> decide)
    rw [decode]
    cases i <;> rfl

/-- Copying a fork inserts the positive branch's ancestry at either ordered
    use of the negative fork, including all earlier marks on both parents. -/
theorem copied_branch (q orig : Request) (i j : Bool) :
    ({orig with binder := inserted (q.branch i) orig.binder} : Request).branch j =
      inserted (q.branch i) (orig.branch j) := rfl

/-- Read both auxiliary marks at their allocated nodes after the actual COMM. -/
theorem fork_branches {I : Input} (step : RefFire o r f u)
    (comm : f.action = actionOf .dupPos .dupNeg false)
    (hp : ((history I r.past).lookup f.positiveId).bind Label.request = some q)
    (hn : (history I r.past).lookup f.negativeId = some (.fork orig)) (i j : Bool) :
    let branch := fun (id : Nat) (b : Bool) =>
      (((history I u.past).lookup id).bind Label.request).map (·.branch b)
    branch (f.before.nextId + i.toNat) j = some (inserted (q.branch i) (orig.branch j)) ∧
    branch (f.before.nextId + (2 + j.toNat)) i = some (q.branch i) := by
  dsimp only
  rw [(offspring step comm hp hn i).1, (offspring step comm hp hn j).2]
  exact ⟨congrArg some (copied_branch q orig i j), rfl⟩

end S8S10.PortOrigin.NativeCommOrigin
