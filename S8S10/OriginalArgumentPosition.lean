import S8S10.IdentityCallerWindow

namespace S8S10.PortOrigin.OriginalArgumentPosition

open Source (Addr)
open Development (Mark Marked Image)
open FiniteSourceHistory (initial step Reach)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)

/-- Every occurrence of the designated mark is an immediate application
    argument. The flag describes how this subtree itself is attached. -/
def OnlyArg (m : Mark) (arg : Bool) : Marked → Prop
  | .var n _ => n = m → arg = true
  | .lam n b => (n = m → arg = true) ∧ OnlyArg m false b
  | .app n f a => (n = m → arg = true) ∧ OnlyArg m false f ∧ OnlyArg m true a

private theorem weaken (h : OnlyArg m false s) : OnlyArg m b s := by
  cases s <;> simp_all [OnlyArg]

private theorem pushed (raw : m.copies = []) {tags : List Addr} (nonempty : tags ≠ []) (s : Marked) (a : Bool) :
    OnlyArg m a (s.push tags) := by
  have apart (n : Mark) : (⟨n.origin,tags ++ n.copies⟩ : Mark) ≠ m := by
    intro eq
    have e := congrArg Mark.copies eq
    simp_all
  induction s generalizing a with
  | var n k => exact fun eq => (apart n eq).elim
  | lam n b ih => exact ⟨fun eq => (apart n eq).elim,ih false⟩
  | app n f b hf hb => exact ⟨fun eq => (apart n eq).elim,hf false,hb true⟩

private theorem substituted (raw : m.copies = []) (h : OnlyArg m a s) (σ : Nat → Image) :
    OnlyArg m a (s.subst σ) := by
  induction s generalizing a σ with
  | var n k =>
    cases e : σ k with
    | index => simpa [Marked.subst,e,OnlyArg] using h
    | actual v => simpa [Marked.subst,e] using pushed raw (tags := n.copies ++ [n.origin]) (by simp) v a
  | lam n b ih => exact ⟨h.1,ih h.2 _⟩
  | app n f v hf hv => exact ⟨h.1,hf h.2.1 _,hv h.2.2 _⟩

private theorem across (raw : m.copies = []) (h : OnlyArg m a s) (fire : step s c = some u) : OnlyArg m a u := by
  induction c generalizing s u a with
  | nil =>
    cases s with
    | var | lam => cases fire
    | app app f v =>
      cases f with
      | var | app => cases fire
      | lam l b =>
        cases Option.some.inj fire
        exact weaken (substituted raw h.2.1.2 _)
  | cons d c ih =>
    cases s with
    | var => cases fire
    | lam l b =>
      cases d <;> first | contradiction | skip
      rw [FiniteSourceHistory.step_body] at fire
      obtain ⟨z,sub,rfl⟩ := Option.map_eq_some_iff.mp fire
      exact ⟨h.1,ih h.2 sub⟩
    | app n f v =>
      cases d with
      | body => cases f <;> cases fire
      | fn =>
        rw [FiniteSourceHistory.step_fn] at fire
        obtain ⟨z,sub,rfl⟩ := Option.map_eq_some_iff.mp fire
        exact ⟨h.1,ih h.2.1 sub,h.2.2⟩
      | arg =>
        rw [FiniteSourceHistory.step_arg] at fire
        obtain ⟨z,sub,rfl⟩ := Option.map_eq_some_iff.mp fire
        exact ⟨h.1,h.2.1,ih h.2.2 sub⟩

private def side : Bool → Addr → Bool
  | a,[] => a
  | _,d::ds => side (d == .arg) ds

private theorem last_arg (p : Addr) : side a (p ++ [.arg]) = true := by
  induction p generalizing a with
  | nil => rfl
  | cons d p ih => exact ih

private theorem by_address (s : Marked) (h : ∀ q, markAt s q = some m → side a q = true) : OnlyArg m a s := by
  induction s generalizing a with
  | var n k => exact fun eq => h [] (congrArg some eq)
  | lam n b ih => exact ⟨fun eq => h [] (congrArg some eq),ih fun q p => h (.body::q) p⟩
  | app n f v hf hv => exact ⟨fun eq => h [] (congrArg some eq),hf fun q p => h (.fn::q) p,hv fun q p => h (.arg::q) p⟩

private theorem initial_raw (t : Term) (p : Addr) (atM : markAt (initial t) p = some m) : m.copies = [] := by
  have present (s : Marked) (q : Addr) (read : markAt s q = some m) : ∃ v, Source.subtermAt s.erase q = some v := by
    induction q generalizing s with
    | nil => cases s <;> exact ⟨_,rfl⟩
    | cons d q ih => cases s <;> cases d <;> first | cases read | exact ih _ read
  obtain ⟨part,found⟩ := present (initial t) p atM
  rw [FiniteSourceHistory.initial_erase] at found
  exact congrArg Mark.copies (Option.some.inj (atM.symm.trans (SourceVariableHistory.at_source found)))

private theorem no_head (ok : OnlyArg m a s) (redex : subtree s c = some (.app n (.lam m b) v)) : False := by
  induction c generalizing a s with
  | nil =>
    have same : s = .app n (.lam m b) v := by simpa [subtree] using redex
    subst s
    exact Bool.noConfusion (ok.2.1.1 rfl)
  | cons d c ih =>
    cases s <;> cases d <;> first | cases redex | exact ih ok.2 redex | exact ih ok.2.1 redex | exact ih ok.2.2 redex

/-- An initial argument occurrence cannot itself become the function
    of a redex with its original mark, on any finite source schedule. -/
theorem no_original_head (atArg : markAt (initial t) (p ++ [.arg]) = some m) (path : Reach (initial t) s)
    (redex : subtree s c = some (.app n (.lam m b) v)) : False := by
  have raw := initial_raw _ _ atArg
  have free := SourceMarkWords.initial_free t
  have start : OnlyArg m false (initial t) := by
    apply by_address
    intro q atQ
    have eq := Option.some.inj ((SourceMarkWords.address_of_read free atQ).symm.trans
      (SourceMarkWords.address_of_read free atArg))
    exact eq ▸ last_arg p
  have go {s u} (steps : Reach s u) (h : OnlyArg m false s) : OnlyArg m false u := by
    induction steps with
    | refl => exact h
    | cons fire _ ih => exact ih (across raw h fire)
  exact no_head (go path start) redex

theorem no_window (hit : IdentityCallerWindow.identity? f (initial t) = some (c,m)) :
    ¬ MultiOwnerBodyReturn.HasWindow t f := by
  obtain ⟨_,_,_,redex⟩ := IdentityCallerWindow.identified hit
  have loc : markAt (initial t) (c ++ [.arg]) = some f.row.caller := (DynamicBinderPorts.under redex [.arg]).trans rfl
  rintro ⟨_,_,_,ran,⟨w⟩⟩
  exact no_original_head loc (FiniteSourceHistory.reach_of_run ran) w.redex

end S8S10.PortOrigin.OriginalArgumentPosition
