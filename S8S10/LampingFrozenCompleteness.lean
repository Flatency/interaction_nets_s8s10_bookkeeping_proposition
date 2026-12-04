import S8S10.LampingTerminalPaths
import S8S10.FrozenDiscardIdentity
import Lamping.Lambda.LOHistory

namespace S8S10.PortOrigin.LampingFrozenCompleteness

open Lamping
open LampingProjection (encode betaNF_encode)
open Schedule (Steps Terminal)

/-- The source selector and Flatency's selector contract at the same address
    and yield the same de Bruijn term, including under lambda binders. -/
theorem selected {t u : Term} (hit : t.nextBeta = some u) :
    ∃ p, Lambda.loRedex (encode t) = some p ∧ Lambda.BetaAt (encode t) p (encode u) := by
  induction t generalizing u with
  | var i => contradiction
  | lam b ih =>
    obtain ⟨v,step,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨p,loc,bod,arg,atPos,replace⟩ := ih step
    exact ⟨.body :: p,by simp [encode,Lambda.loRedex,loc],bod,arg,atPos,
      by simp [encode,Lambda.replaceAt,replace]⟩
  | app f a ihf iha =>
    by_cases lam : f.isLam = true
    · cases f with
      | lam b =>
        cases hit
        exact ⟨[],rfl,_,_,rfl,congrArg some (LampingProjection.contract b a).symm⟩
      | var | app => contradiction
    · have neutral : ¬ Lambda.IsRedex (.app (encode f) (encode a)) := by
        cases f <;> simp_all [encode,Lambda.IsRedex,Term.isLam]
      have search : (Term.app f a).nextBeta =
          (match f.nextBeta with
           | some f' => some (.app f' a)
           | none => a.nextBeta.map (.app f)) := by
        cases f <;> first | rfl | contradiction
      rw [search] at hit
      cases left : f.nextBeta with
      | some f' =>
        rw [left] at hit
        cases hit
        obtain ⟨p,loc,bod,arg,atPos,replace⟩ := ihf left
        exact ⟨.fn :: p,by simp only [encode,Lambda.loRedex,if_neg neutral,loc],bod,arg,atPos,
          by simp [encode,Lambda.replaceAt,replace]⟩
      | none =>
        rw [left] at hit
        obtain ⟨a',step,rfl⟩ := Option.map_eq_some_iff.mp hit
        have skip := (Lambda.loRedex_none_iff _).mpr
          ((betaNF_encode _).mpr ((Term.nextBeta_none_iff _).mp left))
        obtain ⟨p,loc,bod,arg,atPos,replace⟩ := iha step
        exact ⟨.arg :: p,by simp only [encode,Lambda.loRedex,if_neg neutral,skip,loc,Option.map_some],
          bod,arg,atPos,by simp [encode,Lambda.replaceAt,replace]⟩

private theorem replay {a n : Lambda.Term} {rho : Lambda.ParallelHistory a n}
    (ordered : Lambda.LOHistory rho) (t : Term) (start : encode t = a) :
    ∃ k v, Steps (fun s u : Term => s.nextBeta = some u) k t v ∧ encode v = n := by
  induction ordered generalizing t with
  | nil => exact ⟨0,t,.nil,start⟩
  | cons head loc _ ih =>
    subst_vars
    cases found : t.nextBeta with
    | none =>
      have normal := (betaNF_encode _).mpr ((Term.nextBeta_none_iff _).mp found)
      exact False.elim (normal ⟨_,head.redex⟩)
    | some u =>
      obtain ⟨p,which,edge⟩ := selected found
      cases which.symm.trans loc
      obtain ⟨k,v,tail,last⟩ := ih u (edge.unique head)
      exact ⟨k+1,v,.cons found tail,last⟩

/-- Standardization of the project's executable source search, for open as
    well as closed terms. The length counts source contractions only. -/
theorem normalFormOf_iff {t v : Term} : t.NormalFormOf v ↔
    v.normal = true ∧ ∃ k, Steps (fun s u : Term => s.nextBeta = some u) k t v := by
  have sound {s u : Term} {k} (path : Steps (fun x y : Term => x.nextBeta = some y) k s u) :
      s.Reduces u := by
    induction path with
    | nil => exact .refl _
    | cons step _ tail => exact .step (Term.nextBeta_sound step) tail
  constructor
  · intro nf
    have has : Lambda.HasNF (encode t) :=
      ⟨encode v,LampingProjection.encode_reduces nf.1,(betaNF_encode _).mpr nf.2⟩
    obtain ⟨n,_,ordered,normal⟩ := has.exists_lo
    obtain ⟨k,w,trace,last⟩ := replay ordered t rfl
    have normalW := (betaNF_encode w).mp (last ▸ normal)
    have same := nf.unique (show t.NormalFormOf w from ⟨sound trace,normalW⟩)
    exact ⟨nf.2,k,same ▸ trace⟩
  · rintro ⟨normal,_,trace⟩
    exact ⟨sound trace,normal⟩

/-- Existence of a whole-net halt with the full oracle history intact. -/
def Halts (o : Oracle) (s : RefState) : Prop :=
  ∃ k r, Steps (RefStep o) k s r ∧ Terminal (RefStep o) r

/-- One inverse image obligation on compiled closed terms. Each endpoint
    starts with its own initial history; the intervening native states need
    not represent freshly recompiled terms. -/
def ExpansionClosed (o : Oracle) : Prop :=
  ∀ {t u : Term}, t.Closed → t.nextBeta = some u →
    Halts o (refInit allLAPP u) → Halts o (refInit allLAPP t)

private theorem normal_halts (o : Oracle) {t : Term} (closed : t.Closed) (normal : t.normal = true) :
    Halts o (refInit allLAPP t) := by
  obtain ⟨r,finish⟩ := ConservativeCopyBound.normal_finish closed normal allLAPP o
  obtain ⟨⟨n,_,run⟩,halt⟩ := ReferenceDriver.sound finish
  exact ⟨n,r,run,halt⟩

theorem halts_of_expansion (expands : ExpansionClosed o) (closed : t.Closed) (nf : t.NormalFormOf v) :
    Halts o (refInit allLAPP t) := by
  obtain ⟨normal,_,trace⟩ := normalFormOf_iff.mp nf
  clear nf
  induction trace with
  | nil => exact normal_halts o closed normal
  | cons step _ ih => exact expands closed step (ih ((Term.nextBeta_sound step).scoped closed) normal)

/-- The same completeness test works with any fixed root observation whose
    terminal soundness has been established separately. -/
theorem adequate_of_sound_iff (meaning : Paired) (o : Oracle) (obs : ReferenceObservation)
    (sound : ∀ {A t n r}, t.Closed → Steps (RefStep o) n (refInit A t) r →
      Terminal (RefStep o) r → ∃ v, obs.denotes r v ∧ t.NormalFormOf v) :
    ReferenceAdequate meaning o obs ↔ Answers meaning o ∧ ExpansionClosed o := by
  constructor
  · intro spec
    refine ⟨spec.answers,?_⟩
    rintro t u closed step ⟨k,r,run,halt⟩
    have edge := Term.nextBeta_sound step
    obtain ⟨v,_,uNF⟩ := sound (edge.scoped closed) run halt
    obtain ⟨n,s,pre,stop,_⟩ := spec.frozenComplete closed
      (show t.NormalFormOf v from ⟨.step edge uNF.1,uNF.2⟩)
    exact ⟨n,s,pre,stop⟩
  · rintro ⟨answers,expands⟩
    refine { answers := answers, sound := sound, frozenComplete := ?_ }
    intro t v closed nf
    obtain ⟨n,r,pre,stop⟩ := halts_of_expansion expands closed nf
    obtain ⟨w,readW,normalW⟩ := sound closed pre stop
    exact ⟨n,r,pre,stop,normalW.unique nf ▸ readW⟩

/-- For the lineage reader, the open parts of reference adequacy are the
    admissibility of fan answers, terminal path coverage on every placement,
    and inverse closure for one selected source contraction. -/
theorem referenceAdequate_iff (meaning : Paired) (o : Oracle) :
    ReferenceAdequate meaning o LineageRootObservation.observation ↔ Answers meaning o ∧
      (∀ {A t n r}, t.Closed → Steps (RefStep o) n (refInit A t) r →
        Terminal (RefStep o) r → LampingTerminalPaths.Certificate t r.net (LampingTerminalPaths.referenceKeys r)) ∧
      ExpansionClosed o := by
  constructor
  · intro spec
    obtain ⟨answers,paths,_⟩ := (LampingTerminalPaths.referenceAdequate_iff _ _).mp spec
    exact ⟨answers,paths,((adequate_of_sound_iff _ _ _ spec.sound).mp spec).2⟩
  · rintro ⟨answers,paths,expands⟩
    apply (LampingTerminalPaths.referenceAdequate_iff _ _).mpr
    refine ⟨answers,paths,?_⟩
    rintro t closed ⟨v,result⟩
    exact halts_of_expansion expands closed ((LampingProjection.lampingResult_iff closed).mp result)

/-- At a root redex, simulation of the source expansion can begin at the
    actual native residual after demand rotation and beta, keeping its log. -/
theorem root_expansion (o : Oracle) (closed : (FrozenHeadBeta.source b a).Closed)
    (resume : Halts o (refInit allLAPP (b.instantiate a)) → Halts o (FrozenHeadBeta.afterBeta b a)) :
    Halts o (refInit allLAPP (b.instantiate a)) → Halts o (FrozenHeadBeta.initial b a) := by
  intro next
  obtain ⟨k,r,tail,stop⟩ := resume next
  obtain ⟨rotate,beta⟩ := FrozenHeadBeta.two_firings o closed
  exact ⟨k+2,r,.cons ⟨_,rotate⟩ (.cons ⟨_,beta⟩ tail),stop⟩

/-- For (λx. I) a the actual residual after beta always finishes, for any
    oracle and any closed operand, including a divergent one. All erasing
    steps run on the native net and form part of the terminal witness. -/
theorem discard_residual (o : Oracle) {a : Term} (closed : a.Closed) :
    Halts o (FrozenHeadBeta.afterBeta ErasingIdentityPrefix.I a) := by
  have wf := reference_compiled_wellFormed (ErasingIdentityPrefix.closed closed)
    (ErasingIdentityPrefix.trace o closed).steps
  obtain ⟨⟨_,finish⟩,_⟩ := ErasureRegion.terminates wf (FrozenDiscardIdentity.only_erasing closed) o
  obtain ⟨⟨k,_,tail⟩,stop⟩ := ReferenceDriver.sound finish
  exact ⟨k+2,_,.cons ⟨_,ErasingIdentityPrefix.spreadStep o closed⟩
    (.cons ⟨_,ErasingIdentityPrefix.cancelStep o closed⟩ tail),stop⟩

end S8S10.PortOrigin.LampingFrozenCompleteness
