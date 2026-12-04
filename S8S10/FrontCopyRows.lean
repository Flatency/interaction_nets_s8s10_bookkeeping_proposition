import S8S10.FrontCopyFanHistory

namespace S8S10.PortOrigin.FrontCopyFanHistory

open ResidualRequests (Descriptor Valid)

private theorem copy_valid (outerOK : Valid t p) (innerOK : Valid t n) (side : Bool) :
    Valid t (copied p n side) := by
  let fork := {n with front := false}
  have ok : Valid t fork := ⟨innerOK.lexical,innerOK.inhabited,innerOK.origin,innerOK.wellScoped⟩
  have result := ResidualRequests.copied_valid outerOK ok side
  exact ⟨result.lexical,result.inhabited,result.origin,result.wellScoped⟩

private theorem birth_valid (hp : Valid t p) (hn : Valid t n) (found : born p n k = some d) :
    Valid t d := by
  unfold born at found
  split at found <;> cases found
  · exact copy_valid hp hn false
  · exact copy_valid hp hn true
  all_goals exact ⟨hp.lexical,hp.inhabited,hp.origin,hp.wellScoped⟩

theorem history_valid (baseOK : ∀ i q, base i = some q → SourceForkRequests.Truth t q)
    (found : history base past k = some d) : Valid t d := by
  induction past generalizing k d with
  | nil =>
    obtain ⟨q,hit,eq⟩ := Option.map_eq_some_iff.mp found
    cases eq; exact ⟨baseOK _ _ hit,trivial,rfl,trivial⟩
  | cons f past ih =>
    change advance _ f k = some d at found
    unfold advance at found
    split at found
    · split at found <;> first | contradiction | exact ih found
    · split at found
      · contradiction
      · obtain ⟨p,x,rest⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨n,y,z⟩ := Option.bind_eq_some_iff.mp rest
        exact birth_valid (ih x) (ih y) z
      · split at found
        · obtain ⟨q,h,e⟩ := Option.map_eq_some_iff.mp found
          cases e; have v := ih h; exact ⟨v.lexical,v.inhabited,v.origin,v.wellScoped⟩
        · split at found
          · obtain ⟨q,h,e⟩ := Option.map_eq_some_iff.mp found
            cases e; have v := ih h; exact ⟨v.lexical,v.inhabited,v.origin,v.wellScoped⟩
          · contradiction

theorem valid_on_prefix (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : requestAt r n = some d) : Valid t d := by
  apply history_valid (found := hit)
  intro id q fromSource
  rw [SourcePlacementRecovery.fork_of_steps closed pre] at fromSource
  exact SourceForkRequests.truth (A := A) (n := id) fromSource

/-- At an actual COMM, both newborn rows have inhabitants with disjoint
    source-use histories, including when the negative parent is a front.
    Source normalizability and the correctness of earlier choices are not
    required for this statement about the records. -/
theorem comm_rows (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (comm : f.action.pairing = some false) :
    ∃ p n, requestAt r f.positiveId = some p ∧ requestAt r f.negativeId = some n ∧
      (∀ b : Bool, requestAt u (f.before.nextId + b.toNat) = some (copied p n b) ∧
        Valid t (copied p n b) ∧ ∃ m, m ∈ (copied p n b).owner.marks) ∧
      (∀ m ∈ (copied p n false).owner.marks, m ∉ (copied p n true).owner.marks) := by
  cases fire with
  | @fire i j a b rhs pair patch =>
    by_cases both : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := both
      have bit : o r i j = false := Option.some.inj comm
      obtain ⟨p,x,_⟩ := represents closed pre pair.2.1 (.inl rfl)
      obtain ⟨n,y,_⟩ := represents closed pre pair.2.2.1 (.inr rfl)
      have vp := valid_on_prefix closed pre x
      have vn := valid_on_prefix closed pre y
      refine ⟨p,n,x,y,?_,ResidualRequests.disjoint_marks vp.lexical n⟩
      intro side
      have valid := copy_valid vp vn side
      refine ⟨?_,valid,ResidualRequests.exists_mark valid.inhabited⟩
      have base : (fun id => (SourcePlacementRecovery.fork?
          (⟨contract nativeSignature r.net i j .dupPos .dupNeg rhs,
            frameOf o r i j .dupPos .dupNeg :: r.past⟩ : RefState) id).bind SourceForkRequests.fromOrigin) =
          (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) := rfl
      unfold requestAt
      rw [base]
      change advance (requestAt r) _ _ = _
      have above : ¬ r.net.nextId + side.toNat < r.net.nextId := by omega
      cases side <;> simp [frameOf,actionOf,advance,born,bit,x,y,
        show ¬ r.net.nextId + 1 < r.net.nextId by omega]
    · simp [frameOf,actionOf,both] at comm

end S8S10.PortOrigin.FrontCopyFanHistory
