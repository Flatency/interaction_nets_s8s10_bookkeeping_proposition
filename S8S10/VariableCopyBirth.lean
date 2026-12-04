import S8S10.SourceCopyOwner

namespace S8S10.PortOrigin.VariableCopyBirth

open Source (Addr subtermAt)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)
open Development (Mark Marked Image)
open FiniteSourceHistory (step)

def Var : Marked → Mark → Prop
  | .var n _, m => n = m
  | .lam _ b, m => Var b m
  | .app _ f a, m => Var f m ∨ Var a m

theorem var_iff : Var s x ↔ ∃ p k, markAt s p = some x ∧ subtermAt s.erase p = some (.var k) := by
  induction s with
  | var m i =>
    constructor
    · rintro rfl; exact ⟨[],i,rfl,rfl⟩
    · rintro ⟨p,k,h,_⟩
      cases p with
      | nil => exact Option.some.inj h
      | cons d p => cases d <;> cases h
  | lam m s ih =>
    rw [Var,ih]
    constructor
    · rintro ⟨p,k,h,v⟩; exact ⟨.body :: p,k,h,v⟩
    · rintro ⟨p,k,h,v⟩
      cases p with
      | nil => cases v
      | cons d p => cases d <;> first | exact ⟨p,k,h,v⟩ | cases h
  | app m f a hf ha =>
    rw [Var,hf,ha]
    constructor
    · rintro (⟨p,k,h,v⟩ | ⟨p,k,h,v⟩)
      · exact ⟨.fn :: p,k,h,v⟩
      · exact ⟨.arg :: p,k,h,v⟩
    · rintro ⟨p,k,h,v⟩
      cases p with
      | nil => cases v
      | cons d p => cases d <;> first | exact .inl ⟨p,k,h,v⟩ | exact .inr ⟨p,k,h,v⟩ | cases h

private theorem renamed (s : Marked) (ρ : Nat → Nat) : Var (s.rename ρ) x ↔ Var s x := by
  induction s generalizing ρ with
  | var => rfl
  | lam m b ih => apply ih
  | app m f a hf ha => simp [Marked.rename,Var,hf,ha]

private theorem pushed (s : Marked) (u : Mark) : Var (s.push (SourceMarkWords.code u)) x →
    ∃ old, Var s old ∧ x = Lineage.inserted u old := by
  induction s with
  | var m i => exact fun h => ⟨m,rfl,h.symm⟩
  | lam m b ih => exact ih
  | app m f a hf ha =>
    rintro (left | right)
    · obtain ⟨y,hy,rfl⟩ := hf left; exact ⟨y,.inl hy,rfl⟩
    · obtain ⟨y,hy,rfl⟩ := ha right; exact ⟨y,.inr hy,rfl⟩

/-- Inverting a substitution reveals the actual free-index use and the
    variable occurrence in its argument, even under intervening lambdas. -/
private theorem subst_var (body : Marked) (σ : Nat → Image) (h : Var (body.subst σ) x) :
    Var body x ∨ ∃ k a p m y, σ k = .actual a ∧ markAt body p = some m ∧
      subtermAt body.erase p = some (.var (k + p.count .body)) ∧ Var a y ∧ x = Lineage.inserted m y := by
  induction body generalizing σ with
  | var m k =>
    cases e : σ k with
    | index j => exact .inl (by simpa [Marked.subst,e,Var] using h)
    | actual a =>
      obtain ⟨y,inA,rfl⟩ := pushed a m (by simpa [Marked.subst,e,SourceMarkWords.code] using h)
      exact .inr ⟨k,a,[],m,y,e,rfl,by simp [subtermAt,Marked.erase],inA,rfl⟩
  | lam m s ih =>
    rcases ih (Development.liftImage σ) h with old | ⟨k,a,p,n,y,im,atN,atV,hit,eq⟩
    · exact .inl old
    · cases k with
      | zero => contradiction
      | succ k =>
        cases e : σ k with
        | index => simp [Development.liftImage,e] at im
        | actual o =>
          simp [Development.liftImage,e] at im; subst a
          exact .inr ⟨k,o,.body::p,n,y,e,atN,by simpa [subtermAt,Marked.erase,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using atV,
            (renamed ..).mp hit,eq⟩
  | app a f s hf hs =>
    rcases h with fHit | sHit
    · rcases hf σ fHit with old | ⟨k,v,p,n,y,im,atN,atV,hit,eq⟩
      · exact .inl (.inl old)
      · exact .inr ⟨k,v,.fn::p,n,y,im,atN,by simpa [subtermAt,Marked.erase] using atV,hit,eq⟩
    · rcases hs σ sHit with old | ⟨k,v,p,n,y,im,atN,atV,hit,eq⟩
      · exact .inl (.inr old)
      · exact .inr ⟨k,v,.arg::p,n,y,im,atN,by simpa [subtermAt,Marked.erase] using atV,hit,eq⟩

/-- Data on the input side of a real redex. No output mark or owner is tested. -/
def From (s : Marked) (cut : Addr) (use old : Mark) : Prop := ∃ app lam body arg p q k,
  subtree s cut = some (.app app (.lam lam body) arg) ∧
  subtermAt body.erase p = some (.var (p.count .body)) ∧ markAt body p = some use ∧
  markAt arg q = some old ∧ subtermAt arg.erase q = some (.var k)

theorem parent_var (h : From s cut m x) : Var s x := by
  obtain ⟨app,lam,body,arg,_,q,k,redex,_,_,atX,leaf⟩ := h
  refine var_iff.mpr ⟨cut ++ .arg :: q,k,(DynamicBinderPorts.under redex _).trans atX,?_⟩
  have syntax_ : subtermAt s.erase cut = some (.app (.lam body.erase) arg.erase) := by rw [CompiledIdentityWindows.erased_subtree,redex]; rfl
  exact (LampingProjection.descend syntax_ _).trans leaf

theorem cases_step (fire : step s cut = some u) (h : Var u x) :
    Var s x ∨ ∃ m y, From s cut m y ∧ x = Lineage.inserted m y := by
  induction cut generalizing s u with
  | nil =>
    cases s with
    | var | lam => cases fire
    | app ma f arg =>
      cases f with
      | var | app => cases fire
      | lam l b =>
        cases fire
        rcases subst_var b (fun | 0 => .actual arg | k+1 => .index k) h with old | ⟨k,a,p,m,y,im,atM,leaf,hit,eq⟩
        · exact .inl (.inl old)
        · cases k <;> cases im
          obtain ⟨q,n,atY,atV⟩ := var_iff.mp hit
          exact .inr ⟨m,y,⟨ma,l,b,arg,p,q,n,rfl,by simpa using leaf,atM,atY,atV⟩,eq⟩
  | cons d cut ih =>
    cases s with
    | var => cases d <;> cases fire
    | lam m s =>
      cases d <;> try contradiction
      rw [FiniteSourceHistory.step_body,Option.map_eq_some_iff] at fire
      obtain ⟨z,f,rfl⟩ := fire
      exact ih f h
    | app m f a =>
      cases d with
      | body => cases f <;> cases fire
      | fn =>
        rw [FiniteSourceHistory.step_fn,Option.map_eq_some_iff] at fire
        obtain ⟨z,move,rfl⟩ := fire
        rcases h with h | h
        · exact (ih move h).imp Or.inl id
        · exact .inl (.inr h)
      | arg =>
        rw [FiniteSourceHistory.step_arg,Option.map_eq_some_iff] at fire
        obtain ⟨z,move,rfl⟩ := fire
        rcases h with h | h
        · exact .inl (.inl h)
        · exact (ih move h).imp Or.inr id

end S8S10.PortOrigin.VariableCopyBirth
