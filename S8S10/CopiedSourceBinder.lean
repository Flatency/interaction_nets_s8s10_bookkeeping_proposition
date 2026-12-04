import S8S10.CompiledIdentityWindows

namespace S8S10.PortOrigin.CopiedSourceBinder

open Source (Addr subtermAt binderAt)
open Development (Marked Mark inst)
open RepeatedSource (markAt)

/-- A lambda inside the argument owns the designated occurrence, at an
    arbitrary distance under applications and additional binders. -/
def Owns (t : Term) (owner inside : Addr) : Prop :=
  ∃ body, subtermAt t owner = some (.lam body) ∧
    subtermAt body inside = some (.var (inside.count .body))

private theorem at_append (t : Term) (xs ys : Addr) :
    subtermAt t (xs ++ ys) = (subtermAt t xs).bind (fun u => subtermAt u ys) := by
  induction xs generalizing t with
  | nil => simp [subtermAt]
  | cons x xs ih => cases t <;> cases x <;> first | exact ih _ | rfl

private theorem rename_at (sub : subtermAt t p = some u) (ρ : Nat → Nat) :
    ∃ τ, subtermAt (t.rename ρ) p = some (u.rename τ) := by
  induction p generalizing t ρ with
  | nil =>
    obtain rfl : t = u := by simpa [subtermAt] using sub
    exact ⟨ρ,by simp [subtermAt]⟩
  | cons d p ih =>
    cases t <;> cases d <;> first | exact ih sub _ | contradiction

private theorem rename_leaf (ρ : Nat → Nat) (k : Nat)
    (sub : subtermAt t p = some (.var (k + p.count .body))) :
    subtermAt (t.rename ρ) p = some (.var (ρ k + p.count .body)) := by
  induction p generalizing t k ρ with
  | nil =>
    obtain rfl : t = .var k := by simpa [subtermAt] using sub
    simp [Term.rename,subtermAt]
  | cons d p ih =>
    cases t with
    | var => cases d <;> cases sub
    | lam body =>
      cases d with
      | fn | arg => cases sub
      | body =>
        have h := ih (t := body) (Term.liftRename ρ) (k+1)
          (by simpa [subtermAt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using sub)
        simpa [Term.rename,Term.liftRename,subtermAt,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
    | app f a => cases d <;> first | exact ih ρ k sub | cases sub

private theorem Owns.rename (h : Owns t owner inside) (ρ : Nat → Nat) : Owns (t.rename ρ) owner inside := by
  obtain ⟨body,lam,leaf⟩ := h
  obtain ⟨τ,atLam⟩ := rename_at lam ρ
  have lifted := rename_leaf (t := body) (p := inside) (Term.liftRename τ) 0 (by simpa using leaf)
  exact ⟨_,atLam,by simpa [Term.liftRename] using lifted⟩

private theorem image_at (σ : Nat → Term) (k : Nat) (h : Owns (σ k) owner inside)
    (use : subtermAt b v = some (.var (k + v.count .body))) :
    ∃ u, subtermAt (b.substitute σ) v = some u ∧ Owns u owner inside := by
  induction v generalizing b k σ with
  | nil =>
    obtain rfl : b = .var k := by simpa [subtermAt] using use
    exact ⟨_,by simp [Term.substitute,subtermAt],h⟩
  | cons d v ih =>
    cases b with
    | var => cases d <;> cases use
    | lam b =>
      cases d with
      | fn | arg => cases use
      | body =>
        apply ih (Term.liftSubst σ) (k+1) (h.rename Nat.succ)
        simpa [subtermAt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using use
    | app f a => cases d <;> first | exact ih σ k h use | cases use

/-- A real substitution keeps every internal binder in its own dynamic
    copy, even for open arguments inserted beneath surrounding lambdas. -/
theorem binder_after (b a : Marked) (owned : Owns a.erase owner inside)
    (use : subtermAt b.erase v = some (.var (v.count .body))) :
    binderAt (inst b a).erase ((v ++ owner) ++ .body :: inside) = some (v ++ owner) := by
  let σ : Nat → Term := fun | 0 => a.erase | i+1 => .var i
  obtain ⟨part,copy,body,lam,leaf⟩ := image_at (v := v) (b := b.erase) σ 0 owned (by simpa using use)
  rw [Development.erase_inst]
  apply Source.binderAt_of_body_index (b := body) _ leaf
  rw [at_append]
  change (subtermAt (b.erase.substitute σ) v).bind _ = _
  rw [copy]
  exact lam

/-- Fix a local binder address. Its two occurrences after copying are
    indistinguishable by that local address alone. An occurrence belongs
    to the binder at the other use exactly when the uses coincide. The
    returned binder mark also retains the older copy history. -/
theorem same_copy_iff (b a : Marked) (owned : Owns a.erase owner inside)
    (use₁ : subtermAt b.erase v = some (.var (v.count .body)))
    (use₂ : subtermAt b.erase w = some (.var (w.count .body)))
    (mark₂ : markAt b w = some selected) (binder : markAt a owner = some original) :
    (binderAt (inst b a).erase ((v ++ owner) ++ .body :: inside) = some (w ++ owner) ↔ v = w) ∧
    markAt (inst b a) (w ++ owner) = some (Lineage.inserted selected original) := by
  rw [binder_after b a owned use₁,Development.mark_after_inst b a w owner selected use₂ mark₂,binder]
  simp [Lineage.inserted,List.append_assoc]

private theorem in_context {whole part : Marked} (found : RepeatedLocalHistory.subtree whole cut = some part) :
    subtermAt whole.erase cut = some part.erase ∧
      ∀ path, markAt whole (cut ++ path) = markAt part path := by
  induction cut generalizing whole with
  | nil =>
    obtain rfl : whole = part := by simpa [RepeatedLocalHistory.subtree] using found
    exact ⟨by simp [subtermAt],fun _ => rfl⟩
  | cons d cut ih => cases whole <;> cases d <;> first | exact ih found | cases found

/-- Read in the entire post-step term at the addresses of this event.
    Outer contexts and arbitrary older marks are allowed. The variable
    and lambda marks are calculated separately from the input use marks. -/
theorem event (step : FiniteSourceHistory.step s cut = some after_)
    (redex : RepeatedLocalHistory.subtree s cut = some (.app appMark (.lam lamMark b) a))
    (owned : Owns a.erase owner inside)
    (use₁ : subtermAt b.erase v = some (.var (v.count .body)))
    (use₂ : subtermAt b.erase w = some (.var (w.count .body)))
    (at₁ : markAt b v = some m₁) (at₂ : markAt b w = some m₂)
    (variableMark : markAt a (owner ++ .body :: inside) = some x)
    (binderMark : markAt a owner = some y) :
    (binderAt after_.erase ((cut ++ (v ++ owner)) ++ .body :: inside) = some (cut ++ (w ++ owner)) ↔ v = w) ∧
    markAt after_ (cut ++ (v ++ (owner ++ .body :: inside))) = some (Lineage.inserted m₁ x) ∧
    markAt after_ (cut ++ (w ++ owner)) = some (Lineage.inserted m₂ y) := by
  have born := RepeatedLocalHistory.subtree_after_step step
  simp only [RepeatedLocalHistory.contractumAt,redex] at born
  obtain ⟨part,marks⟩ := in_context (part := inst b a) born
  let σ : Nat → Term := fun | 0 => a.erase | i+1 => .var i
  obtain ⟨image,copy,body,lam,leaf⟩ := image_at (v := v) (b := b.erase) σ 0 owned (by simpa using use₁)
  have under : subtermAt after_.erase (cut ++ (v ++ owner)) = some (.lam body) := by
    rw [at_append,part]
    change subtermAt (inst b a).erase (v ++ owner) = _
    rw [at_append,Development.erase_inst]
    change (subtermAt (b.erase.substitute σ) v).bind _ = _
    rw [copy]
    exact lam
  rw [Source.binderAt_of_body_index under leaf,marks,marks,
    Development.mark_after_inst b a _ _ _ use₁ at₁,Development.mark_after_inst b a _ _ _ use₂ at₂,
    variableMark,binderMark]
  simp [Lineage.inserted,List.append_assoc]

theorem inserted_injective (m n old : Mark) : Lineage.inserted m old = Lineage.inserted n old ↔ m = n := by
  constructor
  · intro h
    have eq := congrArg Mark.copies h
    change (m.copies ++ [m.origin]) ++ old.copies = (n.copies ++ [n.origin]) ++ old.copies at eq
    have ends := congrArg List.reverse (List.append_cancel_right eq)
    cases m
    cases n
    simpa using ends
  · rintro rfl
    rfl

/-- Two substitutions may have different bodies, arguments and selected
    addresses. For descendants of the same marked ancestor their output
    marks agree exactly when the *dynamic* source uses agree. -/
theorem marks_across_events
    (use₁ : subtermAt b₁.erase v₁ = some (.var (v₁.count .body)))
    (use₂ : subtermAt b₂.erase v₂ = some (.var (v₂.count .body)))
    (at₁ : markAt b₁ v₁ = some m₁) (at₂ : markAt b₂ v₂ = some m₂)
    (old₁ : markAt a₁ p₁ = some ancestor) (old₂ : markAt a₂ p₂ = some ancestor) :
    markAt (inst b₁ a₁) (v₁ ++ p₁) = markAt (inst b₂ a₂) (v₂ ++ p₂) ↔ m₁ = m₂ := by
  rw [Development.mark_after_inst b₁ a₁ _ _ _ use₁ at₁,Development.mark_after_inst b₂ a₂ _ _ _ use₂ at₂,old₁,old₂]
  change some (Lineage.inserted m₁ ancestor) = some (Lineage.inserted m₂ ancestor) ↔ _
  rw [Option.some.injEq,inserted_injective]

private theorem subst_free_leaf (σ : Nat → Term) (idx level : Nat)
    (use : subtermAt body v = some (.var (idx + v.count .body)))
    (leaf : subtermAt (σ idx) q = some (.var (level + q.count .body))) :
    subtermAt (body.substitute σ) (v ++ q) =
      some (.var (level + v.count .body + q.count .body)) := by
  induction v generalizing body idx level σ with
  | nil =>
    obtain rfl : body = .var idx := by simpa [subtermAt] using use
    simpa [Term.substitute] using leaf
  | cons d v ih =>
    cases body with
    | var => cases d <;> cases use
    | lam b =>
      cases d with
      | fn | arg => cases use
      | body =>
        have copied := ih (body := b) (Term.liftSubst σ) (idx+1) (level+1)
          (by simpa [subtermAt,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using use)
          (rename_leaf Nat.succ level leaf)
        simpa [Term.substitute,subtermAt,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using copied
    | app f a => cases d <;> first | exact ih σ idx level use leaf | cases use

private theorem owner_of_leaf (leaf : subtermAt s (owner ++ .body :: p) = some (.var (p.count .body))) :
    binderAt s (owner ++ .body :: p) = some owner := by
  rw [at_append] at leaf
  cases h : subtermAt s owner with
  | none => simp [h] at leaf
  | some t =>
    cases t with
    | var | app => simp [h,subtermAt] at leaf
    | lam body => exact Source.binderAt_of_body_index h (by simpa [h,subtermAt] using leaf)

/-- A variable free in the actual argument can refer to a lambda enclosing
    the redex. Every new copy resolves to that same enclosing source address,
    including uses beneath additional binders in the substituted body. -/
theorem enclosing_event {owner gap : Addr}
    (fire : FiniteSourceHistory.step s (owner ++ .body :: gap) = some u)
    (redex : RepeatedLocalHistory.subtree s (owner ++ .body :: gap) =
      some (.app appMark (.lam lamMark b) a))
    (leaf : subtermAt a.erase q = some (.var (gap.count .body + q.count .body)))
    (use : subtermAt b.erase v = some (.var (v.count .body))) :
    binderAt s.erase ((owner ++ .body :: gap) ++ .arg :: q) = some owner ∧
    binderAt u.erase ((owner ++ .body :: gap) ++ (v ++ q)) = some owner := by
  have before := (in_context redex).1
  have born := RepeatedLocalHistory.subtree_after_step fire
  simp only [RepeatedLocalHistory.contractumAt,redex] at born
  have after_ := (in_context (part := inst b a) born).1
  let σ : Nat → Term := fun | 0 => a.erase | i+1 => .var i
  have image := subst_free_leaf (q := q) (v := v) (body := b.erase) σ 0 (gap.count .body) (by simpa using use) leaf
  have original : subtermAt s.erase ((owner ++ .body :: gap) ++ .arg :: q) = some (.var (gap.count .body + q.count .body)) := by
    rw [at_append,before]
    exact leaf
  have copied : subtermAt u.erase ((owner ++ .body :: gap) ++ (v ++ q)) =
      some (.var (gap.count .body + v.count .body + q.count .body)) := by
    rw [at_append,after_]
    simpa only [Development.erase_inst] using image
  constructor <;> simp only [List.append_assoc,List.cons_append] at * <;> apply owner_of_leaf
  · simpa using original
  · simpa [Nat.add_assoc] using copied

end S8S10.PortOrigin.CopiedSourceBinder
