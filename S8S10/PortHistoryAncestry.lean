import S8S10.PortHistory

namespace S8S10.PortOrigin.PortHistory

open Development (Mark Marked)
open Source (Addr binderAt)
open FiniteSourceHistory (initial run Reach reach_of_run)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open EagerBodySources (parents)

private theorem leaf_mark (atPart : subtree s p = some part)
    (leaf : (v,x) ∈ LambdaSocketRows.leaves p part) : markAt s v = some x := by
  obtain ⟨q,k,rfl,atVar⟩ := (LambdaSocketGeometry.leaf_iff _).mp leaf
  apply (DynamicBinderPorts.under atPart q).trans
  simpa using (DynamicBinderPorts.under atVar []).trans (show markAt (.var x k) [] = some x from rfl)

private theorem binder_mark (atPart : subtree s p = some (.lam b obj)) : markAt s p = some b := by
  simpa using (DynamicBinderPorts.under atPart []).trans (show markAt (.lam b obj) [] = some b from rfl)

theorem Window.located (w : Window) (hit : z ∈ (w.source t s).wires i j) :
    ∃ v a, markAt s v = some z.1 ∧ markAt s a = some z.2 ∧ binderAt s.erase v = some a := by
  rcases z with ⟨x,b⟩
  cases w with
  | body k =>
    obtain ⟨_,_,_,_,p,pm,n,nm,rfl,v,leaf,lex⟩ := SparseGroupedSource.mem_wires.mp hit
    have nAt := (GroupedSocketDomain.shell_iff.mp nm).2.1
    apply Exists.intro v; apply Exists.intro p.1
    refine ⟨leaf_mark (p := n.1 ++ [.body]) ?_ leaf,binder_mark (GroupedSocketDomain.shell_iff.mp pm).2.1,lex⟩
    rw [CompiledIdentityWindows.subtree_append,nAt]; change subtree n.2.2 [] = some n.2.2; cases n.2.2 <;> rfl
  | operand k =>
    obtain ⟨_,_,_,_,p,pm,n,nm,rfl,v,leaf,lex⟩ := GateOperandSource.mem_wires.mp hit
    obtain ⟨⟨f,nAt⟩,_⟩ := GateOperandSource.application_iff.mp nm
    apply Exists.intro v; apply Exists.intro p.1
    refine ⟨leaf_mark (p := n.1 ++ [.arg]) ?_ leaf,binder_mark (GroupedSocketDomain.shell_iff.mp pm).2.1,lex⟩
    rw [CompiledIdentityWindows.subtree_append,nAt]; change subtree n.2.2 [] = some n.2.2; cases n.2.2 <;> rfl

structure Checkpoint where
  state : Marked
  allowed : List Wire

/-- Chronological constraints are listed nearest first. Each checkpoint
    stores only the bindings in the actual selected column of its window. -/
def History.earlier (h : History t q ps s) (i : Bool) : List Checkpoint :=
  match h with
  | .start _ _ => []
  | @History.cross _ q _ s _ _ prior side _ _ =>
    ⟨s,(q.last.source t s).wires i side⟩ :: prior.earlier i

private theorem follow (a : Reach s u) (b : Reach u v) : Reach s v := by
  induction a with
  | refl => exact b
  | cons h _ ih => exact .cons h (ih b)

theorem History.checkpoint_reachable (h : History t q ps s) (m : c ∈ h.earlier i) :
    Reach (initial t) c.state ∧ Reach c.state s := by
  induction h with
  | start => simp [earlier] at m
  | cross prior side w leg ih =>
    cases List.mem_cons.mp m with
    | inl eq => cases eq; exact ⟨reach_of_run prior.legal,reach_of_run leg⟩
    | inr previous =>
      obtain ⟨start,pre⟩ := ih previous
      exact ⟨start,follow pre (reach_of_run leg)⟩

def Checkpoint.accepts (c : Checkpoint) (z : Wire) := ∃ a, parents c.state z = some a ∧ a ∈ c.allowed

/-- Test the final variable and binder directly against every prior port.
    The same pair of dynamic marks must satisfy all of them. Dropping the
    intermediate *ancestor computations* here does not discard any of the
    earlier port constraints. -/
theorem History.wire_iff (h : History t q ps s) (i j : Bool) (z : Wire) :
    z ∈ (h.read (sourceRead t)).wires i j ↔
      z ∈ (q.last.source t s).wires i j ∧ ∀ c ∈ h.earlier i, c.accepts z := by
  induction h generalizing j z with
  | start => simp [read,earlier,Plan.last,sourceRead]
  | @cross prev ps s ds u h side w leg ih =>
    change z ∈ ((h.read (sourceRead t)).extend (w.source t u) s side).wires i j ↔
      z ∈ (w.source t u).wires i j ∧ ∀ c ∈ _ :: h.earlier i, c.accepts z
    rw [Table.extend_mem]
    apply and_congr_right
    intro now_
    obtain ⟨v,b,atV,atB,_⟩ := w.located now_
    have same (c : Checkpoint) (mem : c ∈ h.earlier i) (a : Wire) (eq : parents s z = some a) :
        c.accepts a ↔ c.accepts z := by
      obtain ⟨base,past⟩ := h.checkpoint_reachable mem
      have e := CheckpointAncestorComposition.parents_through base past (reach_of_run leg) atV atB
      change (parents s z).bind (parents c.state) = parents c.state z at e
      rw [eq,Option.bind_some] at e
      simp only [Checkpoint.accepts,e]
    constructor
    · rintro ⟨a,eq,old⟩
      obtain ⟨last,prior⟩ := (ih side a).mp old
      intro c mem
      cases List.mem_cons.mp mem with
      | inl id_ => cases id_; exact ⟨a,eq,last⟩
      | inr earlier => exact (same c earlier a eq).mp (prior c earlier)
    · intro prior
      obtain ⟨a,eq,last⟩ := prior _ (.head _)
      exact ⟨a,eq,(ih side a).mpr ⟨last,fun c mem => (same c mem a eq).mpr (prior c (.tail _ mem))⟩⟩

end S8S10.PortOrigin.PortHistory
