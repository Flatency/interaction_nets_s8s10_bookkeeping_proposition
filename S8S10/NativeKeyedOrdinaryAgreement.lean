import S8S10.NativeOrdinaryView

/-! Agreement when both existing readers succeed at the same cursor.
No conversion of arbitrary keyed paths into ordinary paths is asserted. -/
namespace S8S10.PortOrigin.NativeBalancedFanRead

private theorem visible [DecidableEq K] (key : Nat → Tag → K)
    (seen : DemandTransparentRead.view g e ≠ .stuck) (ctx : FanContext.Context K) :
    (rawMove g key e ctx).1 = DemandTransparentRead.view g e := by
  rw [NativeOrdinaryComponentRead.native_view] at seen ⊢
  unfold rawMove
  cases mate : Readback.mate g e with
  | none => rfl
  | some ep =>
    cases ep with
    | pin => rfl
    | port n slot =>
      cases lab : Readback.label g n with
      | none => simp only [lab,Option.map_none]; rfl
      | some tag =>
        cases tag <;> rcases slot with _|_|_|slot
        all_goals first | rfl | (simp_all [action,NativeOrdinaryComponentRead.classify])

private theorem lookup_position (hit : env[j]? = some n) : j ∈ positions env n :=
  List.mem_filterMap.mpr ⟨(n,j),List.mk_mem_zipIdx_iff_getElem?.mpr hit,by simp⟩

/-- On an ordinary successful path, keyed stacks can only add transparent
negative-fan pushes. A successful keyed variable check forces the same
unique de Bruijn index as the ordinary first-index reader. -/
theorem agrees [DecidableEq K] (key : Nat → Tag → K)
    (ordinary : DemandTransparentRead.readAt g fuel env e = some v)
    (keyed : rawRead g key other env ctx e = some t) : t = v := by
  induction fuel generalizing other env ctx e t v with
  | zero => contradiction
  | succ fuel ih =>
    have seen : DemandTransparentRead.view g e ≠ .stuck := by
      intro h; simp [DemandTransparentRead.readAt,h] at ordinary
    have same := visible key seen ctx
    obtain ⟨layer,next,move⟩ : ∃ layer next, rawMove g key e ctx = (layer,next) :=
      ⟨_,_,rfl⟩
    rw [move] at same
    dsimp only at same
    subst layer
    cases other with
    | zero => contradiction
    | succ other =>
      cases layer : DemandTransparentRead.view g e
      all_goals simp only [DemandTransparentRead.readAt,layer] at ordinary
      all_goals simp only [rawRead,decode.eq_2,move,layer] at keyed
      case stuck => contradiction
      case binder n =>
        obtain ⟨j,found,rfl⟩ := Option.map_eq_some_iff.mp ordinary
        split at keyed <;> try contradiction
        rename_i i positionsEq
        cases Option.some.inj keyed
        have atJ : env[j.val]? = some n := by
          have facts := List.finIdxOf?_eq_some_iff.mp found
          exact List.getElem?_eq_some_iff.mpr ⟨j.isLt,facts.1⟩
        have single := lookup_position atJ
        rw [positionsEq,List.mem_singleton] at single
        exact congrArg Term.var single.symm
      case abstraction n =>
        obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp ordinary
        obtain ⟨c,body',rfl⟩ := Option.map_eq_some_iff.mp keyed
        exact congrArg Term.lam (ih body body')
      case application f a =>
        obtain ⟨u,fn,rest⟩ := Option.bind_eq_some_iff.mp ordinary
        obtain ⟨v,arg,rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨u',fn',rest⟩ := Option.bind_eq_some_iff.mp keyed
        obtain ⟨v',arg',rfl⟩ := Option.map_eq_some_iff.mp rest
        rw [ih fn fn',ih arg arg']
      case follow e => exact ih ordinary keyed

end S8S10.PortOrigin.NativeBalancedFanRead
