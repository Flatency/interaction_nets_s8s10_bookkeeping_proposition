import S8S10.FrozenHeadSchedule
import S8S10.ContractColorExtension
import S8S10.WireObservation

namespace S8S10.FrozenHeadWires

open FrozenHeadBeta ContractWire ContractColorExtension

/-- Pull an exterior coloring back to the original root redex. Node 0
    is the demand, 1 the suspended application and 2 the lambda. The
    binder and argument share the one existential color; the body leads
    to the principal of the surviving demand. -/
def pull (demand : Nat) (arg : Bool) (c : Endpoint → Bool) : Endpoint → Bool
  | .pin k => c (.pin k)
  | .port n s =>
    if n = 0 then if s = 1 then c (.port demand 1) else false
    else if n = 1 then if s = 1 then arg else false
    else if n = 2 then
      if s = 1 then arg else if s = 2 then c (.port demand 0) else false
    else c (.port n s)

private theorem seams (c : Endpoint → Bool) {h : Nat} (big : 2 < h)
    (beta rotate : Nat → Bool) :
    (Mono (rhsColor h (oldColor 2 h 2 c beta false) rotate) LazyIdentitySpine.patch.wires ∧
     Mono (rhsColor fresh c beta) IdentityBetaContext.patch.wires) ↔
    rotate 0 = beta 2 ∧ rotate 1 = false ∧ c (.port (h+1) 0) = beta 3 ∧
      rotate 2 = c (.port (h+1) 1) ∧ beta 0 = beta 2 ∧ beta 1 = beta 3 := by
  have mono {paint : Endpoint → Bool} {ws : List Wire} {a b : Endpoint} :
      Mono paint ((a,b)::ws) ↔ paint a = paint b ∧ Mono paint ws := by
    constructor
    · intro h
      exact ⟨h _ _ (.head _),fun _ _ e => h _ _ (.tail _ e)⟩
    · rintro ⟨first,rest⟩ u v member
      rcases List.mem_cons.mp member with eq | tail
      · cases eq; exact first
      · exact rest _ _ tail
  have nil (paint : Endpoint → Bool) : Mono paint [] := fun _ _ h => by cases h
  have h2 : h ≠ 2 := by omega
  have h1 : h ≠ 1 := by omega
  simp [LazyIdentitySpine.patch,IdentityBetaContext.patch,mono,nil,rhsColor,oldColor,lift,
    newEnd,oldEnd,h2,h1,and_assoc]

private theorem at_old (ct : (source b x).Closed) {e : Endpoint} (wire : (initial b x).net.HasWire e v)
    (c : Endpoint → Bool) (beta rotate : Nat → Bool)
    (fields : rotate 0 = beta 2 ∧ rotate 1 = false ∧ c (.port (base b x+1) 0) = beta 3 ∧
      rotate 2 = c (.port (base b x+1) 1) ∧ beta 0 = beta 2 ∧ beta 1 = beta 3) :
    oldColor 1 0 2 (oldColor 2 (base b x) 2 c beta false) rotate false e =
      pull (base b x + 1) (beta 0) c e := by
  obtain ⟨arg,fn,body,ret,binder,out⟩ := fields
  have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed allLAPP _ ct)
  have head := rotation_active b x
  cases e with
  | pin => rfl
  | port n s =>
    have older : n < base b x := FanNativeWires.below_of_wire reg wire
    by_cases d : n = 0
    · subst n
      have bound := FanNativeWires.slot_of_wire reg head.2.2.1 wire
      change s ≤ 1 at bound
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> simp [oldColor,oldEnd,lift,pull,ret]
    by_cases a : n = 1
    · subst n
      have bound := FanNativeWires.slot_of_wire reg head.2.1 wire
      change s ≤ 2 at bound
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
        simp [oldColor,oldEnd,lift,pull,arg,fn,binder]
    by_cases l : n = 2
    · subst n
      obtain ⟨t,node,limit⟩ := reg.declared (FanNativeWires.end_of_wire wire)
      have lab : t = .lam := by
        have keep := contract_retains_node (s := nativeSignature) (i := 1) (j := 0)
          (a := .lapp) (b := .nfrcNeg) (rhs := LazyIdentitySpine.patch) node (by decide) (by decide)
        have wf := (two_firings (fun _ _ _ => false) ct).1.wellFormed (compileRoot_wellFormed _ _ ct)
        exact (FanNativeWires.Regular.of_wellFormed wf).tag_eq keep (beta_active ct).2.1
      subst t
      change s ≤ 2 at limit
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
        simp [oldColor,oldEnd,lift,pull,out,body]
    simp [oldColor,oldEnd,lift,pull,d,a,l,Nat.ne_of_lt older]

/-- Exact incidence of the entire two-step residual, including garbage.
    Only the color on the substitution wire is hidden. -/
theorem mono_iff (ct : (source b x).Closed) (c : Endpoint → Bool) :
    Mono c (afterBeta b x).net.wires ↔
      ∃ arg, Mono (pull (base b x+1) arg c) (initial b x).net.wires := by
  let h := base b x
  have wf := compileRoot_wellFormed allLAPP _ ct
  have first := rotation_active b x
  have second := beta_active ct
  have big : 2 < h := by
    have lo := (initial b x).net.lt_nextId_of_mem first.2.1
    change 1 < h at lo
    have ne : 2 ≠ h := second.1
    omega
  have rotation := contract_iff wf first (nativeRhs_valid _ _ false LazyIdentitySpine.patch rfl)
  have beta := contract_iff ((two_firings (fun _ _ _ => false) ct).1.wellFormed wf) second
    (nativeRhs_valid _ _ false IdentityBetaContext.patch rfl) c false
  apply beta.trans
  constructor
  · rintro ⟨bs,mid,patch⟩
    obtain ⟨rs,incoming,rot⟩ := (rotation _ false).mp mid
    have fields := (seams c big bs rs).mp ⟨rot,patch⟩
    refine ⟨bs 0,fun u v edge => ?_⟩
    exact (at_old ct (Or.inl edge) c bs rs fields).symm.trans
      ((incoming _ _ edge).trans (at_old ct (Or.inr edge) c bs rs fields))
  · rintro ⟨arg,input⟩
    let bs : Nat → Bool := fun k => if k = 0 ∨ k = 2 then arg else c (.port (h+1) 0)
    let rs : Nat → Bool := fun k => if k = 0 then arg else if k = 1 then false else c (.port (h+1) 1)
    have fields : rs 0 = bs 2 ∧ rs 1 = false ∧ c (.port (h+1) 0) = bs 3 ∧
        rs 2 = c (.port (h+1) 1) ∧ bs 0 = bs 2 ∧ bs 1 = bs 3 := by simp [rs,bs]
    obtain ⟨rot,patch⟩ := (seams (fresh := (rotated b x).net.nextId) c big bs rs).mpr fields
    refine ⟨bs,(rotation _ false).mpr ⟨rs,?_,rot⟩,patch⟩
    intro u v edge
    exact (at_old ct (Or.inl edge) c bs rs fields).trans
      ((input _ _ edge).trans (at_old ct (Or.inr edge) c bs rs fields).symm)

theorem wire_iff (ct : (source b x).Closed) (e f : Endpoint) :
    (afterBeta b x).net.HasWire e f ↔ e ≠ f ∧ ∀ c arg,
      Mono (pull (base b x+1) arg c) (initial b x).net.wires → c e = c f := by
  have wf := reference_compiled_wellFormed ct (FrozenHeadBeta.trace (fun _ _ _ => false) ct).1.steps
  rw [WireObservation.wire_iff_colors (ContractWirePath.ends_unique wf)]
  apply and_congr_right
  intro _
  constructor
  · exact fun all c arg input => all c ((mono_iff ct c).mpr ⟨arg,input⟩)
  · intro all c result
    obtain ⟨arg,input⟩ := (mono_iff ct c).mp result
    exact all c arg input

end S8S10.FrozenHeadWires
