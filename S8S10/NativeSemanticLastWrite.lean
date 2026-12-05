import S8S10.NativeSemanticLexical

namespace S8S10.PortOrigin.NativeSemanticLastWrite
open NativeSemanticLexical (Tree)
open NativeKeyedStackEffects (Edit PathEdits editAt run)
open NativeKeyedBodyHeads (Descends)
open NativeBalancedFanRead (rawMove)

/-- Ordinary visible layers can push, but cannot perform a positive
principal pop. This concerns the actual ports, not a guessed key support. -/
theorem no_pop [DecidableEq K] {key : Nat → Tag → K}
    (visible : DemandTransparentRead.view g e ≠ .stuck) :
    editAt g key name e ctx ≠ some (.pop b) := by
  intro hit
  cases mate : Readback.mate g e with
  | none => simp [editAt,mate] at hit
  | some ep => cases ep with
    | pin => simp [editAt,mate] at hit
    | port n slot =>
      cases label : Readback.label g n with
      | none => simp [editAt,mate,label] at hit
      | some tag =>
        cases tag <;> rcases slot with _|_|_|slot <;> simp only [editAt,mate,label] at hit
        all_goals try contradiction
        all_goals try (split at hit <;> simp_all)
        all_goals exact (visible (by simp only [DemandTransparentRead.view,Readback.view,mate,label]; rfl)).elim

private theorem prefix_no_pop [DecidableEq K] {key : Nat → Tag → K}
    (tree : Tree g env e t) : ∀ b, Edit.pop b ∉ (editAt g key name e ctx).toList := by
  intro b mem
  exact no_pop tree.visible (Option.mem_toList.mp mem)

/-- The actual edits on the entire semantic descent, including transparent
seams before abstractions and applications, have no pops. -/
theorem path_edits [DecidableEq K] {key : Nat → Tag → K}
    (tree : Tree g env e t)
    (path : Descends (rawMove g key) env ctx e targetEnv targetCtx q) (name : K) :
    ∃ es, PathEdits g key name ctx e targetCtx q es ∧ ∀ b, Edit.pop b ∉ es := by
  induction path generalizing t with
  | here => exact ⟨[],.here,by simp⟩
  | lam step rest ih =>
    obtain ⟨u,child⟩ := NativeSemanticLexical.descendant tree (.lam step .here)
    obtain ⟨es,edits,free⟩ := ih child
    exact ⟨_,.next step .lam edits,by intro b; simp only [List.mem_append,not_or]; exact ⟨prefix_no_pop tree b,free b⟩⟩
  | fn step rest ih =>
    obtain ⟨u,child⟩ := NativeSemanticLexical.descendant tree (.fn step .here)
    obtain ⟨es,edits,free⟩ := ih child
    exact ⟨_,.next step .fn edits,by intro b; simp only [List.mem_append,not_or]; exact ⟨prefix_no_pop tree b,free b⟩⟩
  | arg step rest ih =>
    obtain ⟨u,child⟩ := NativeSemanticLexical.descendant tree (.arg step .here)
    obtain ⟨es,edits,free⟩ := ih child
    exact ⟨_,.next step .arg edits,by intro b; simp only [List.mem_append,not_or]; exact ⟨prefix_no_pop tree b,free b⟩⟩
  | follow step rest ih =>
    obtain ⟨u,child⟩ := NativeSemanticLexical.descendant tree (.follow step .here)
    obtain ⟨es,edits,free⟩ := ih child
    exact ⟨_,.next step .follow edits,by intro b; simp only [List.mem_append,not_or]; exact ⟨prefix_no_pop tree b,free b⟩⟩

/-- Last chronological push; pop cases are excluded by path_edits. -/
def lastWrite : List Edit → Option Bool
  | [] => none
  | .push b :: rest => (lastWrite rest).or (some b)
  | .pop _ :: rest => lastWrite rest

theorem run_head (free : ∀ b, Edit.pop b ∉ es)
    (execution : run es old = some next) :
    next.head? = (lastWrite es).or old.head? := by
  induction es generalizing old with
  | nil => cases execution; rfl
  | cons op es ih =>
    cases op with
    | pop b => exact (free b (.head _)).elim
    | push b =>
      have h := ih (fun b mem => free b (.tail _ mem)) execution
      rw [h]
      simp only [lastWrite,List.head?_cons]
      cases lastWrite es <;> rfl

/-- Exact whole-path head equation. It replaces terminal-corridor-only
factorization once semantic seams may occur before syntax. -/
theorem head_at_binder [DecidableEq K] {key : Nat → Tag → K}
    (tree : Tree g env e t)
    (path : Descends (rawMove g key) env ctx e targetEnv targetCtx q)
    (binder : (rawMove g key q targetCtx).1 = .binder owner) (name : K) :
    targetEnv.Nodup ∧ ∃ es, PathEdits g key name ctx e targetCtx q es ∧
      (∀ b, Edit.pop b ∉ es) ∧ (targetCtx name).head? = (lastWrite es).or (ctx name).head? := by
  obtain ⟨es,edits,free⟩ := path_edits tree path name
  exact ⟨NativeSemanticLexical.binder_nodup tree path binder,
    es,edits,free,run_head free edits.exact⟩

theorem head_iff (old next : List Bool) (reported : Option Bool) (execution : next.head? = reported.or old.head?) :
    old.head? = next.head? ↔ ∀ b, reported = some b → old.head? = some b := by
  rw [execution]
  cases reported <;> simp

/-- The selected-binder interface: exact lexical insertion exclusions and
the whole-path last-write test, with no post-beta read or Core premise.
Every outer operand owner is protected, so the previous lexical checks
are preserved rather than weakened to uniqueness of only the cut owner. -/
theorem selected_facts [DecidableEq K] {key : Nat → Tag → K}
    (tree : Tree g (i::Γ) e t)
    (path : Descends (rawMove g key) (i::Γ) ctx e (locals ++ i::Γ) other q)
    (binder : (rawMove g key q other).1 = .binder i) (name : K) :
    ∃ es, PathEdits g key name ctx e other q es ∧ (∀ b, Edit.pop b ∉ es) ∧
      i ∉ Γ ∧ (∀ owner ∈ Γ, owner ∉ locals) ∧
      ((ctx name).head? = (other name).head? ↔
        ∀ b, lastWrite es = some b → (ctx name).head? = some b) := by
  obtain ⟨nd,es,edits,free,effect⟩ := head_at_binder tree path binder name
  have split := List.nodup_append.mp nd
  exact ⟨es,edits,free,(List.nodup_cons.mp split.2.1).1,
    fun owner outer hit => split.2.2 _ hit _ (.tail _ outer) rfl,
    head_iff _ _ _ effect⟩

end S8S10.PortOrigin.NativeSemanticLastWrite
