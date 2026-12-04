import S8S10.VariableCopyBirth

namespace S8S10.PortOrigin.SourceVariableHistory

open Source (Addr subtermAt binderAt)
open Development (Mark Marked)
open FiniteSourceHistory (run step initial Reach)
open RepeatedSource (markAt)
open VariableCopyBirth (Var From)
open VariablePortReference (owner)
open SourceCopyOwner (copiedOwner)

inductive History where
  | source (p : Addr)
  | copy (use : Mark) (previous : History)
  deriving Repr, DecidableEq

def History.variable : History → Mark
  | .source p => ⟨p,[]⟩
  | .copy m h => Lineage.inserted m h.variable

/-- The only lexical lookup is in the original lambda term. Each subsequent
    copy uses the source paths of its use and the already computed owner. -/
def History.binding (t : Term) : History → Option Mark
  | .source p => (binderAt t p).map (⟨·,[]⟩)
  | .copy m h => (h.binding t).map (copiedOwner m)

inductive Realized (t : Term) : List Addr → Marked → History → Prop
  | source (leaf : subtermAt t p = some (.var k)) : Realized t [] (initial t) (.source p)
  | keep (prior : Realized t xs s h) (fire : step s cut = some u) (still : Var u h.variable) :
      Realized t (xs ++ [cut]) u h
  | copy (prior : Realized t xs s h) (fire : step s cut = some u) (birth : From s cut m h.variable) :
      Realized t (xs ++ [cut]) u (.copy m h)

theorem Realized.runs (r : Realized t xs s h) : run (initial t) xs = some s := by
  induction r with
  | source => rfl
  | keep _ fire _ ih | copy _ fire _ ih => simp [FiniteSourceHistory.run_append,ih,run,fire]

theorem at_source (leaf : subtermAt t p = some a) : markAt (initial t) p = some ⟨p,[]⟩ := by
  have sub := CompiledForkBeta.initial_subtree t p
  rw [leaf,Option.map_some] at sub
  simpa using (DynamicBinderPorts.under sub []).trans (show markAt (CompiledForkBeta.stamp p a) [] = some ⟨p,[]⟩ by cases a <;> rfl)

private theorem has_owner (ct : t.Closed) (ran : run (initial t) xs = some s) (live : Var s x) :
    ∃ b, owner s x = some b := by
  have find {v : Marked} {n} (ctx : v.erase.Scoped n) (e : SurvivingMarkedWires.Env)
      (enough : ∀ k < n, ∃ b, e k = some b) (exists_ : Var v x) : ∃ b, SurvivingMarkedWires.Wire e v x b := by
    induction v generalizing n e with
    | var m k => obtain ⟨b,h⟩ := enough k ctx; exact ⟨b,exists_,h⟩
    | lam m body ih =>
      apply ih ctx (SurvivingMarkedWires.extend m e) _ exists_
      intro k lt
      cases k with
      | zero => exact ⟨_,rfl⟩
      | succ k => exact enough k (Nat.lt_of_succ_lt_succ lt)
    | app m f a hf ha =>
      rcases exists_ with l | r
      · obtain ⟨_,h⟩ := hf ctx.1 e enough l; exact ⟨_,.inl h⟩
      · obtain ⟨_,h⟩ := ha ctx.2 e enough r; exact ⟨_,.inr h⟩
  have red := (FiniteSourceHistory.reach_of_run ran).erase
  rw [FiniteSourceHistory.initial_erase] at red
  obtain ⟨b,wire⟩ := find (red.scoped ct) (fun _ => none) (by simp) live
  exact ⟨b,(SurvivingMarkedWires.wire_iff_owner ran).mp wire⟩

private theorem start_value (leaf : subtermAt t p = some (.var k)) :
    owner (initial t) ⟨p,[]⟩ = (History.source p).binding t := by
  simp only [owner,SourceMarkWords.address_of_read (SourceMarkWords.initial_free _) (at_source leaf),
    FiniteSourceHistory.initial_erase,History.binding]
  change (binderAt t p).bind (markAt (initial t)) = _
  cases bound : binderAt t p with
  | none => rfl
  | some a =>
    obtain ⟨_,_,_,atLam,_⟩ := LexicalSubterm.binder_iff.mp bound
    exact at_source atLam

/-- Agreement for arbitrary realizations of the same finite record. Neither
    the resulting binder, physical IDs nor a pairing choice occur in Realized. -/
theorem Realized.sound (ct : t.Closed) (r : Realized t xs s h) :
    ∃ b, h.binding t = some b ∧ owner s h.variable = some b := by
  induction r with
  | source leaf =>
    have live := VariableCopyBirth.var_iff.mpr ⟨_,_,at_source leaf,by rwa [FiniteSourceHistory.initial_erase]⟩
    obtain ⟨b,v⟩ := has_owner ct (xs := []) rfl live
    exact ⟨b,(start_value leaf).symm.trans v,v⟩
  | @keep xs s h cut u prior fire still ih =>
    obtain ⟨b,value,old⟩ := ih
    have ran := prior.runs
    have now : run (initial t) (xs ++ [cut]) = some u := by simp [FiniteSourceHistory.run_append,ran,run,fire]
    obtain ⟨a,edge⟩ := has_owner ct now still
    obtain ⟨_,_,atX,_,_⟩ := (VariablePortReference.owner_iff ran).mp old
    have safe := SurvivingMarkedWires.safe_here
      (SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)) (SourceMarkWords.word_mem atX)
    have back := SurvivingMarkedWires.owner_back ran (.cons fire (.refl _)) safe edge
    cases Option.some.inj (old.symm.trans back)
    exact ⟨_,value,edge⟩
  | copy prior fire birth ih =>
    obtain ⟨b,value,old⟩ := ih
    obtain ⟨_,_,_,_,_,_,_,redex,use,atM,atX,_⟩ := birth
    exact ⟨_,by simp [History.binding,value],SourceCopyOwner.at_beta prior.runs fire redex use atM atX old⟩

/-- Every variable in an arbitrary finite source run has at least one
    such history, including variables below lambdas and inside garbage. -/
theorem complete (ran : run (initial t) xs = some s) (live : Var s x) :
    ∃ h, Realized t xs s h ∧ h.variable = x := by
  let All (ps : List Addr) (z : Marked) := ∀ x, Var z x → ∃ h, Realized t ps z h ∧ h.variable = x
  have extend {ps : List Addr} {z : Marked} (all_ : All ps z) {q v} (fire : step z q = some v) : All (ps ++ [q]) v := by
    intro m present
    rcases VariableCopyBirth.cases_step fire present with old | ⟨use,y,birth,rfl⟩
    · obtain ⟨h,prior,rfl⟩ := all_ m old
      exact ⟨h,.keep prior fire present,rfl⟩
    · obtain ⟨h,prior,rfl⟩ := all_ y (VariableCopyBirth.parent_var birth)
      exact ⟨.copy use h,.copy prior fire birth,rfl⟩
  have go {z} (ys : List Addr) {ps v} (all_ : All ps z) (run_ : run z ys = some v) : All (ps ++ ys) v := by
    induction ys generalizing ps z with
    | nil => cases Option.some.inj run_; simpa using all_
    | cons q qs ih =>
      obtain ⟨u,fire,rest⟩ := Option.bind_eq_some_iff.mp run_
      simpa [List.append_assoc] using ih (extend all_ fire) rest
  have first : All [] (initial t) := by
    intro m seen
    obtain ⟨p,k,atM,atV⟩ := VariableCopyBirth.var_iff.mp seen
    rw [FiniteSourceHistory.initial_erase] at atV
    exact ⟨.source p,.source atV,Option.some.inj ((at_source atV).symm.trans atM)⟩
  exact go xs first ran x live

end S8S10.PortOrigin.SourceVariableHistory
