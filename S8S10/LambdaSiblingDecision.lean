import S8S10.FrontCopyFanHistory
import S8S10.IdentityNativeMeeting

namespace S8S10.PortOrigin.LambdaSiblingDecision

open FrontCopyFanHistory (requestAt history advance compareRequests keyAt)
open Schedule (Steps Trace)

private theorem compiled_history (closed : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    requestAt r = history (SourceForkRequests.lookup A t) r.past := by
  unfold requestAt
  congr 1
  funext i
  exact congrArg (fun x => x.bind SourceForkRequests.fromOrigin)
    (SourcePlacementRecovery.fork_of_steps closed pre i)

private theorem delayed_request {id : Nat} (closed : t.Closed) (pre : Steps (RefStep o) k (refInit A t) u)
    (tail : Trace (RefFire o) fs u v) (live : (id,tag) ∈ u.net.nodes)
    (away : ∀ g ∈ fs, id ≠ g.positiveId ∧ id ≠ g.negativeId) : requestAt v id = requestAt u id := by
  induction tail generalizing k with
  | nil => rfl
  | @cons s f mid fs v edge _ ih =>
    have post := pre.snoc (show RefStep o s mid from ⟨f,edge⟩)
    obtain ⟨hi,hj⟩ := away f (by simp)
    have rest := fun g (hg : g ∈ fs) => away g (List.mem_cons_of_mem _ hg)
    apply Eq.trans (ih post (by
      cases edge with
      | @fire i j _ _ _ _ _ =>
        apply List.mem_append_left _ (List.mem_filter.mpr ⟨live,?_⟩)
        change (id != i && id != j) = true
        simpa using And.intro hi hj) rest)
    rw [compiled_history closed pre,compiled_history closed post]
    cases edge with
    | fire _ _ => simp_all [history,advance,frameOf,Net.lt_nextId_of_mem live]

/-- Both surviving fronts carry the same descriptor as the actual negative parent,
    with its front flag set. Intervening fan interactions may use either rule. -/
theorem descriptors (closed : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (spread : RefFire o r f u) (lam : f.action.positive = .lam) (dup : f.action.negative = .dupNeg)
    (tail : Trace (RefFire o) fs u v)
    (apart : ∀ g ∈ fs, DisjointPair g.positiveId g.negativeId (f.before.nextId+2) (f.before.nextId+3)) :
    ∃ d, requestAt r f.negativeId = some d ∧
      requestAt v (f.before.nextId+2) = some d.asFront ∧ requestAt v (f.before.nextId+3) = some d.asFront := by
  have post := pre.snoc (show RefStep o r u from ⟨f,spread⟩)
  cases spread with
  | @fire i j a b rhs redex patch =>
    change a = .lam at lam
    change b = .dupNeg at dup
    subst a
    subst b
    cases Option.some.inj ((IdentityNativeMeeting.native_patch _).symm.trans patch)
    obtain ⟨d,found,_⟩ := FrontCopyFanHistory.represents closed pre redex.2.2.1 (.inr rfl)
    have front (slot : Nat) (tag : Tag) (mem : (slot,tag) ∈ IdentityNativeMeeting.nativePatch.nodes)
        (away : ∀ g ∈ fs, r.net.nextId+slot ≠ g.positiveId ∧ r.net.nextId+slot ≠ g.negativeId) :
        requestAt v (r.net.nextId+slot) = some d.asFront := by
      rw [delayed_request closed post tail
        (List.mem_append_right _ (List.mem_map.mpr ⟨(slot,tag),mem,rfl⟩)) away]
      rw [compiled_history closed pre] at found
      rw [compiled_history closed post]
      have above : ¬ r.net.nextId+slot < r.net.nextId := by omega
      simp [history,advance,actionOf,frameOf,found,above]
    exact ⟨d,found,front 2 .dupPos (by decide) (fun g mem => ⟨(apart g mem).1,(apart g mem).2.1⟩),
      front 3 .dupNeg (by decide) (fun g mem => (apart g mem).2.2)⟩

/-- A lambda spread and the subsequent native frames determine the sibling answer
    even when the two principals have yet to meet. -/
theorem ann (closed : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (spread : RefFire o r f u) (lam : f.action.positive = .lam) (dup : f.action.negative = .dupNeg)
    (tail : Trace (RefFire o) fs u v)
    (apart : ∀ g ∈ fs, DisjointPair g.positiveId g.negativeId (f.before.nextId+2) (f.before.nextId+3)) :
    compareRequests v (f.before.nextId+2) (f.before.nextId+3) = true := by
  obtain ⟨_,_,hp,hn⟩ := descriptors closed pre spread lam dup tail apart
  simp [compareRequests,keyAt,hp,hn]

/-- With a wire from the original binder to its body, the two fronts are an
    active pair at birth and remain so throughout any disjoint delay. -/
theorem active (closed : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (spread : RefFire o r f u) (lam : f.action.positive = .lam) (dup : f.action.negative = .dupNeg)
    (wire : f.before.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (tail : Trace (RefFire o) fs u v)
    (apart : ∀ g ∈ fs, DisjointPair g.positiveId g.negativeId (f.before.nextId+2) (f.before.nextId+3)) :
    ActiveAt nativeSignature v.net (f.before.nextId+2) (f.before.nextId+3) .dupPos .dupNeg := by
  have born : ActiveAt nativeSignature u.net (f.before.nextId+2) (f.before.nextId+3) .dupPos .dupNeg := by
    cases spread with
    | @fire i j a b rhs redex patch =>
      change a = .lam at lam
      change b = .dupNeg at dup
      subst a
      subst b
      cases Option.some.inj ((IdentityNativeMeeting.native_patch _).symm.trans patch)
      exact IdentityNativeMeeting.native_active
        (.of_wellFormed (reference_wellFormed pre (compileRoot_wellFormed A t closed))) redex wire
  clear spread
  induction tail with
  | nil => exact born
  | @cons s g mid fs v edge _ ih =>
    apply ih (fun h mem => apart h (List.mem_cons_of_mem _ mem))
    have disj := apart g (by simp)
    cases edge with
    | fire _ _ => exact born.after_disjoint disj

end S8S10.PortOrigin.LambdaSiblingDecision
