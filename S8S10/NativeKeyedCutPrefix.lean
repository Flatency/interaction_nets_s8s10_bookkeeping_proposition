import S8S10.StackTail
import S8S10.NativeKeyedBetaDemandGate
import S8S10.NativeSemanticLexical

namespace S8S10.PortOrigin.NativeKeyedCutPrefix

open NativeBalancedFanRead (rawMove rawRead)
open NativeKeyedBetaBody (Compatible isCut)
open NativeKeyedBetaLeaf (ReadSafe)
open NativeKeyedBetaScopeDemand (queried)
open NativeKeyedStackEffects (PathEdits normalize)
open NativeKeyedPrefixDemand (demand)
open NativeKeyedBodyHeads (Descends)

/-- Replaying the same finite old itinerary transports the complete
operand wire safety and the exact sequence of binder queries. -/
theorem footprint [DecidableEq K] {key : Nat → Tag → K}
    (compatible : Compatible (rawMove g key) fuel ctx other e) :
    (ReadSafe g key i j fuel ctx e ↔ ReadSafe g key i j fuel other e) ∧
    queried (rawMove g key) fuel ctx e = queried (rawMove g key) fuel other e := by
  induction fuel generalizing ctx other e with
  | zero => exact ⟨Iff.rfl,rfl⟩
  | succ n ih =>
    obtain ⟨v,c,first⟩ : ∃ v c, rawMove g key e ctx = (v,c) := ⟨_,_,rfl⟩
    obtain ⟨v',c',second⟩ : ∃ v c, rawMove g key e other = (v,c) := ⟨_,_,rfl⟩
    have same := compatible.1
    simp only [first,second] at same
    subst v'
    cases v <;>
      simp only [Compatible,first,second] at compatible <;>
      simp only [ReadSafe,queried,first,second]
    case stuck => simp
    case binder => simp
    case abstraction =>
      obtain ⟨s,q⟩ := ih compatible.2
      exact ⟨by rw [s],q⟩
    case follow =>
      obtain ⟨s,q⟩ := ih compatible.2
      exact ⟨by rw [s],q⟩
    case application =>
      obtain ⟨sf,qf⟩ := ih compatible.2.1
      obtain ⟨sa,qa⟩ := ih compatible.2.2
      exact ⟨by rw [sf,sa],by rw [qf,qa]⟩

/-- The normalized effect of an actual path, restricted by an observed
cursor's demand and grounded in the actual incoming stack. -/
def RequiresAt [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K)
    (fuel : Nat) (ctx : FanContext.Context K) (origin : Endpoint)
    (other : FanContext.Context K) (site observed : Endpoint) : Prop :=
    ∀ name, ∃ edits effect p rest,
      PathEdits g key name ctx origin other site edits ∧
      normalize edits = some effect ∧
      StackTail.require (demand g key fuel ctx observed name) effect.consume effect.produce = some p ∧
      ctx name = (effect.consume ++ p) ++ rest

/-- The requirement at a real descendant is a concrete entrance
prefix, not a universal quantifier over irrelevant tails. -/
theorem compatible_iff [DecidableEq K] {key : Nat → Tag → K}
    (path : Descends (rawMove g key) env ctx origin targetEnv other site) :
    Compatible (rawMove g key) fuel ctx other observed ↔
    RequiresAt g key fuel ctx origin other site observed := by
  unfold RequiresAt
  rw [NativeKeyedStackEffects.compatible_at_descendant_iff path]
  constructor
  · intro h name
    obtain ⟨es,effect,tail,edits,norm,before,same⟩ := h name
    obtain ⟨p,rest,guard,rfl⟩ := (StackTail.require_spec _ _ _ _).mp same
    exact ⟨es,effect,p,rest,edits,norm,guard,by simpa only [List.append_assoc] using before⟩
  · intro h name
    obtain ⟨es,effect,p,rest,edits,norm,guard,before⟩ := h name
    exact ⟨es,effect,p++rest,edits,norm,by simpa only [List.append_assoc] using before,
      (StackTail.require_spec _ _ _ _).mpr ⟨p,rest,guard,rfl⟩⟩

/-- Old-side proof data for one actually selected beta occurrence.
Neither a successor graph nor a successful successor read is a field. -/
structure Requirements [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K)
    (i j bodyFuel argFuel : Nat) (Γ : List Nat) (ctx : FanContext.Context K) : Prop where
  safe : ReadSafe g key i j argFuel ctx (.port j 1)
  reentry : ∀ {locals other q},
    Descends (rawMove g key) (i::Γ) ctx (.port i 2) (locals ++ i::Γ) other q →
    Readback.mate g q = some (.port j 2) →
    RequiresAt g key bodyFuel ctx (.port i 2) other q (.port i 2)
  cuts : ∀ {locals other q},
    Descends (rawMove g key) (i::Γ) ctx (.port i 2) (locals ++ i::Γ) other q →
    isCut g key i Γ locals other q = true →
    RequiresAt g key argFuel ctx (.port i 2) other q (.port j 1) ∧
    ∀ n ∈ queried (rawMove g key) argFuel ctx (.port j 1), n ∉ locals

/-- Operand wire safety is checked once, at the original entry;
every cut refers to the same query list. -/
theorem Requirements.sites [DecidableEq K] {key : Nat → Tag → K}
    (checks : Requirements g key i j bodyFuel argFuel Γ ctx) :
    NativeKeyedBetaDemandGate.Sites g key i j bodyFuel argFuel Γ ctx := by
  constructor
  · intro _ _ _ path atResult
    exact (compatible_iff path).mpr (checks.reentry path atResult)
  · intro _ _ _ path cut
    obtain ⟨guard,avoid⟩ := checks.cuts path cut
    have comp := (compatible_iff path).mpr guard
    obtain ⟨sameSafe,sameQueries⟩ := footprint (i := i) (j := j) comp
    exact ⟨comp,sameSafe.mp checks.safe,by simpa only [←sameQueries] using avoid⟩

/-- For an old semantic body, even across ordinary-transparent seams,
reentry stack compatibility is automatic; only substitution cuts
need the operand guard and per-site lexical exclusion. -/
theorem visible_sites [DecidableEq K] {key : Nat → Tag → K}
    (tree : NativeSemanticLexical.Tree g (i::Γ) (.port i 2) body)
    (safe : ReadSafe g key i j argFuel ctx (.port j 1))
    (cuts : ∀ {locals other q},
      Descends (rawMove g key) (i::Γ) ctx (.port i 2) (locals ++ i::Γ) other q →
      isCut g key i Γ locals other q = true →
      RequiresAt g key argFuel ctx (.port i 2) other q (.port j 1) ∧
      ∀ n ∈ queried (rawMove g key) argFuel ctx (.port j 1), n ∉ locals) :
    NativeKeyedBetaDemandGate.Sites g key i j bodyFuel argFuel Γ ctx := by
  apply Requirements.sites (checks := ⟨safe,?_,cuts⟩)
  intro _ _ _ path _
  exact (compatible_iff path).mp (NativeSemanticLexical.compatible_all tree)

/-- Scope the interface to actual selected occurrences in a finite keyed
root observation. This supplies the existing beta simulation's old
residual without requiring any ordinary read of the root. -/
theorem frontier [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (old : rawRead g key fuel Γ ctx e = some t)
    (supply : ∀ {env other q k v},
      Descends (rawMove g key) Γ ctx e env other q →
      Readback.mate g q = some (.port j 2) →
      rawRead g key (k+2) env other q = some v →
      Requirements g key i j k (k+1) env other) :
    NativeKeyedUseFrontier.Residual g key i j fuel Γ ctx e :=
  NativeKeyedBetaDemandGate.frontier_residual wf live old
    (fun path onResult hit => (supply path onResult hit).sites)

end S8S10.PortOrigin.NativeKeyedCutPrefix
