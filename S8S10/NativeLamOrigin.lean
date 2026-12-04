import S8S10.NativeBirthOrigin

namespace S8S10.PortOrigin.NativeLamOrigin

open Lineage (Input Label Request history)
open Development (Mark)

private def patch := (nativeRhs false .lam .dupNeg).getD default

private theorem patch_eq (b : Bool) : nativeRhs b .lam .dupNeg = some patch := by
  cases b <;> rfl

variable {I : Input} {r u : RefState} {f : Frame} {m : Mark} {l : Label} {q : Request}

private theorem spread_birth (fire : RefFire o r f u)
    (ha : f.action.positive = .lam) (ht : f.action.negative = .dupNeg)
    (hp : (history I r.past).lookup f.positiveId = some (.syntax m))
    (hn : (history I r.past).lookup f.negativeId = some l) (request : l.request = some q)
    (member : (k,t) ∈ patch.nodes)
    (value : Lineage.spreadLabel patch false .lam q (some (.syntax m)) k = some lab) :
    (history I u.past).lookup (f.before.nextId + k) = some lab := by
  apply Lineage.Square.birth_lookup_some fire (rhs := patch) _ member
  · simpa [Lineage.newborn, ha, ht, hp, hn, request] using value
  · rw [ha, ht]
    exact patch_eq _

/-- Each copied lambda receives the insertion ancestry of the requesting slot. -/
theorem copy_label (fire : RefFire o r f u)
    (ha : f.action.positive = .lam) (ht : f.action.negative = .dupNeg)
    (hp : (history I r.past).lookup f.positiveId = some (.syntax m))
    (hn : (history I r.past).lookup f.negativeId = some l) (request : l.request = some q)
    (i : Bool) :
    (history I u.past).lookup (f.before.nextId + i.toNat) =
      some (.syntax (Lineage.inserted (q.branch i) m)) := by
  apply spread_birth fire ha ht hp hn request (t := .lam)
  · cases i <;> decide
  · cases i <;> rfl

/-- The binder and body fronts both keep the parent request in its original
    branch order. Their anchors record the original lambda and its auxiliary. -/
theorem front_label (fire : RefFire o r f u)
    (ha : f.action.positive = .lam) (ht : f.action.negative = .dupNeg)
    (hp : (history I r.past).lookup f.positiveId = some (.syntax m))
    (hn : (history I r.past).lookup f.negativeId = some l) (request : l.request = some q)
    (side : LamSide) :
    (history I u.past).lookup (f.before.nextId + (if side = .binder then 2 else 3)) =
      some (.front q (some (m, side))) := by
  apply spread_birth fire ha ht hp hn request (t := if side = .binder then .dupPos else .dupNeg)
  · cases side <;> decide
  · cases side <;> rfl

private theorem front_tag (fire : RefFire o r f u)
    (ha : f.action.positive = .lam) (ht : f.action.negative = .dupNeg) (side : LamSide) :
    u.net.nodes.lookup (f.before.nextId + (if side = .binder then 2 else 3)) =
      some (if side = .binder then .dupPos else .dupNeg) := by
  cases fire with
  | @fire x y a t rhs _ selected =>
    change a = .lam at ha
    change t = .dupNeg at ht
    subst a; subst t
    cases Option.some.inj ((patch_eq _).symm.trans selected)
    let kept := r.net.nodes.filter (fun e => e.1 != x && e.1 != y)
    have fresh (k : Nat) : kept.lookup (r.net.nextId+k) = none := by
      apply List.lookup_eq_none_iff.mpr
      intro e mem
      exact bne_iff_ne.mpr (r.net.fresh_disjoint (List.mem_filter.mp mem).1 k).symm
    change (kept ++ patch.nodes.map _).lookup (r.net.nextId + _) = _
    rw [List.lookup_append, fresh, Option.none_or]
    have layout : patch.nodes = [(0,.lam),(1,.lam),(2,.dupPos),(3,.dupNeg)] := rfl
    have skip (d : Nat) : (r.net.nextId + (d+1) == r.net.nextId) = false :=
      beq_eq_false_iff_ne.mpr (by omega)
    cases side <;> simp [layout, List.lookup_cons, skip 0, skip 1, skip 2]

/-- Reading either auxiliary of either new front yields exactly that branch's
    requesting mark at the binder or body of the parent lambda. -/
theorem front_port (fire : RefFire o r f u)
    (ha : f.action.positive = .lam) (ht : f.action.negative = .dupNeg)
    (hp : (history I r.past).lookup f.positiveId = some (.syntax m))
    (hn : (history I r.past).lookup f.negativeId = some l) (request : l.request = some q)
    (side : LamSide) (b : Bool) :
    Lineage.atPort I ⟨u⟩ (f.before.nextId + (if side = .binder then 2 else 3)) b =
      some ⟨m, side, q.branch b⟩ := by
  simp [Lineage.atPort, front_label fire ha ht hp hn request side, front_tag fire ha ht side,
    guard, pure]

end S8S10.PortOrigin.NativeLamOrigin
