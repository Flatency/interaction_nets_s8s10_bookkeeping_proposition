import S8S10.NativeKeyedBetaBody

/-! Positive-fan observations are the only dependence of a finite keyed
read tree on its incoming stack. Negative fans write stacks but do not
inspect them. All footprints below belong to the old physical graph. -/
namespace S8S10.PortOrigin.NativeKeyedObservedKeys
open NativeBalancedFanRead (rawMove rawRead positions)
open NativeKeyedBetaBody (Compatible)

/-- Only a positive principal tests an incoming stack. -/
def headKeys (g : Net Tag) (key : Nat → Tag → K) (e : Endpoint) : List K :=
  match Readback.mate g e with
  | some (.port n 0) => match Readback.label g n with
    | some .dupPos => [key n .dupPos]
    | _ => []
  | _ => []

/-- Dynamic finite footprint, following the actual old cursor and its
successor stacks. A stuck positive test still observes its key. -/
def observed [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) :
    Nat → FanContext.Context K → Endpoint → List K
  | 0,_,_ => []
  | k+1,ctx,e => headKeys g key e ++
    let (v,next) := rawMove g key e ctx
    match v with
    | .abstraction n => observed g key k next (.port n 2)
    | .application f a => observed g key k next f ++ observed g key k next a
    | .follow q => observed g key k next q
    | _ => []

def Agree (P : K → Prop) (left right : FanContext.Context K) : Prop :=
  ∀ k, P k → left k = right k

private theorem push_agree [DecidableEq K] {P : K → Prop} (h : Agree P left right) :
    Agree P (FanContext.push key bit left) (FanContext.push key bit right) := by
  intro k hk
  simp only [FanContext.push,h k hk]

private theorem set_agree [DecidableEq K] {P : K → Prop} (h : Agree P left right) :
    Agree P (NativeBalancedFanRead.setStack left key xs) (NativeBalancedFanRead.setStack right key xs) := by
  intro k hk
  simp only [NativeBalancedFanRead.setStack,h k hk]

/-- A single actual layer preserves equality on any protected key set.
Only its positive-principal key needs protection; negative pushes are free. -/
theorem layer_agree [DecidableEq K] {key : Nat → Tag → K}
    (agree : Agree P left right) (head : ∀ k ∈ headKeys g key e, P k) :
    (rawMove g key e left).1 = (rawMove g key e right).1 ∧
      Agree P (rawMove g key e left).2 (rawMove g key e right).2 := by
  cases mate : Readback.mate g e with
  | none => simpa only [rawMove,mate] using And.intro (Eq.refl Readback.View.stuck) agree
  | some ep => cases ep with
    | pin => simpa only [rawMove,mate] using And.intro (Eq.refl Readback.View.stuck) agree
    | port n s =>
      cases label : Readback.label g n with
      | none => simpa only [rawMove,mate,label,Option.map_none,NativeBalancedFanRead.action] using And.intro (Eq.refl Readback.View.stuck) agree
      | some tag =>
        cases tag <;> rcases s with _|_|_|s <;>
          simp only [rawMove,mate,label,Option.map_some,NativeBalancedFanRead.action,
            NativeOrdinaryComponentRead.classify] <;>
          first | exact ⟨True.intro,agree⟩ | exact ⟨True.intro,push_agree agree⟩ | skip
        have eq : left (key n .dupPos) = right (key n .dupPos) :=
          agree _ (head _ (by simp [headKeys,mate,label]))
        rw [← eq]
        cases left (key n .dupPos) with
        | nil => exact ⟨rfl,agree⟩
        | cons bit tail => exact ⟨rfl,set_agree agree⟩

/-- Initial agreement on only the actually observed old keys implies the
existing body theorem's exact cross-stack Compatible condition. No equality
of final readbacks or source terms is assumed. -/
theorem compatible_of_observed [DecidableEq K] {key : Nat → Tag → K}
    (agree : ∀ k ∈ observed g key fuel left e, left k = right k) :
    Compatible (rawMove g key) fuel left right e := by
  induction fuel generalizing left right e with
  | zero => trivial
  | succ k ih =>
    have layer := layer_agree (P := fun x => x ∈ observed g key (k+1) left e) agree
      (fun x hx => List.mem_append_left _ hx)
    refine ⟨layer.1,?_⟩
    obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e left = (v,next) := ⟨_,_,rfl⟩
    have child {q} (inside : ∀ x ∈ observed g key k next q, x ∈ observed g key (k+1) left e) :
        Compatible (rawMove g key) k next (rawMove g key e right).2 q := by
      apply ih
      intro x hx
      simpa only [step] using layer.2 x (inside x hx)
    cases v <;> simp only [step] <;> first | trivial | skip
    case abstraction n =>
      apply child
      intro x hx
      simp only [observed,step,List.mem_append]
      exact Or.inr hx
    case application f a =>
      constructor
      · apply child
        intro x hx
        simp only [observed,step,List.mem_append]
        exact Or.inr (Or.inl hx)
      · apply child
        intro x hx
        simp only [observed,step,List.mem_append]
        exact Or.inr (Or.inr hx)
    case follow q =>
      apply child
      intro x hx
      simp only [observed,step,List.mem_append]
      exact Or.inr hx

/-- A push to an unobserved key is invisible to this entire old finite tree. -/
theorem compatible_push [DecidableEq K] {key : Nat → Tag → K}
    (unused : name ∉ observed g key fuel ctx e) :
    Compatible (rawMove g key) fuel ctx (FanContext.push name bit ctx) e := by
  apply compatible_of_observed
  intro k member
  have ne : k ≠ name := fun eq => unused (eq ▸ member)
  simp only [FanContext.push,if_neg ne]

theorem compatible_empty [DecidableEq K] {key : Nat → Tag → K}
    (empty : observed g key fuel ctx e = []) :
    Compatible (rawMove g key) fuel ctx other e :=
  compatible_of_observed (by simp [empty])

end S8S10.PortOrigin.NativeKeyedObservedKeys
