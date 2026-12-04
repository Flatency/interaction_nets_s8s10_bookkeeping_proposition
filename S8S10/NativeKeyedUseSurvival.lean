import S8S10.NativeKeyedFrontierInference
import S8S10.NativeAnnEntryGeometry

/-! Infer selected-use survival from polarized active-pair wiring and an
actual old operand read. No post-read or global physical freshness. -/
namespace S8S10.PortOrigin.NativeKeyedUseSurvival
open NativeBalancedFanRead (rawRead rawMove positions)
open NativeKeyedBetaBody (isCut Supported Compatible)
open NativeKeyedBetaLeaf (ReadSafe RenameSafe)
open NativeBetaBodySubstitution (headKept)
open ContractPolarity (AtSign)

/-- Every physical binder use survives a non-direct beta when its operand
successfully reads outside the consumed binder. This is independent of the
use's dynamic stack, finite body path, and all other owner identities. -/
theorem binder_use_away [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (nonidentity : ¬ g.HasWire (.port i 1) (.port i 2))
    (operand : rawRead g key argFuel Γ argCtx (.port j 1) = some a) (fresh : i ∉ Γ)
    (binding : g.HasWire e (.port i 1)) : e.away i j := by
  have positive : AtSign nativeSignature bd g (.port i 1) .pos := ⟨.lam,live.2.1,rfl⟩
  have negative := NativeAnnEntryGeometry.wire_flip wf positive binding.symm
  cases e with
  | pin k => trivial
  | port n slot =>
    obtain ⟨tag,node,decl⟩ := negative
    by_cases ni : n = i
    · subst n
      have eq := (ReadbackSockets.label_of_mem (.of_wellFormed wf) node).symm.trans
        (ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.1)
      cases Option.some.inj eq
      rcases slot with _|_|_|slot
      · contradiction
      · contradiction
      · exact (nonidentity binding.symm).elim
      · simp [nativeSignature,Tag.principal,Tag.aux,Polarity.flip] at decl
    · by_cases nj : n = j
      · subst n
        have eq := (ReadbackSockets.label_of_mem (.of_wellFormed wf) node).symm.trans
          (ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.2.1)
        cases Option.some.inj eq
        rcases slot with _|_|slot
        · have eq := unique_mate (ContractWirePath.ends_unique wf) binding live.2.2.2.2.2.symm
          cases eq
        · have mate := ReadbackSockets.mate_of_wire (.of_wellFormed wf) binding
          have lam := ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.1
          cases argFuel with
          | zero => contradiction
          | succ k =>
            simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,mate,lam,Option.map_some,
              NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at operand
            split at operand <;> try contradiction
            rename_i idx found
            have mem := NativeKeyedBetaBody.positions_at (env := Γ) (n := i) (idx := idx)
              (by rw [found]; simp)
            exact (fresh (List.mem_of_getElem? mem)).elim
        · cases slot <;> simp [nativeSignature,Tag.principal,Tag.aux,Polarity.flip] at decl
      · exact ⟨ni,nj⟩

theorem cut_wire [DecidableEq K] {key : Nat → Tag → K}
    (cut : isCut g key i Γ locals ctx e = true) : g.HasWire e (.port i 1) := by
  unfold isCut at cut
  cases step : (rawMove g key e ctx).1 <;> simp only [step] at cut
  all_goals try contradiction
  rename_i n
  have found : positions (locals ++ i :: Γ) n = [locals.length] := by simpa using cut
  have own := NativeKeyedBetaBody.cut_owner found
  subst n
  exact NativeKeyedBetaBody.binder_wire step

/-- The body-root cut guard is just the existing nonidentity condition. -/
theorem body_notCut [DecidableEq K] {key : Nat → Tag → K}
    (nonidentity : ¬ g.HasWire (.port i 1) (.port i 2)) :
    isCut g key i Γ [] ctx (.port i 2) = false := by
  cases cut : isCut g key i Γ [] ctx (.port i 2)
  · rfl
  · exact (nonidentity (cut_wire cut).symm).elim

/-- Residual old-body obligations, without any use/child entry-survival
checks. Head retention and stack/index transport remain explicit. -/
def Core [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat)
    (Γ : List Nat) (argFuel : Nat) (argCtx : FanContext.Context K) :
    Nat → List Nat → FanContext.Context K → Endpoint → Prop
  | 0,_,_,_ => True
  | k+1,locals,ctx,e =>
    if isCut g key i Γ locals ctx e then
      Compatible (rawMove g key) argFuel argCtx ctx (.port j 1) ∧
      ReadSafe g key i j argFuel ctx (.port j 1) ∧
      RenameSafe (rawMove g key) argFuel (fun k => locals.length+k) Γ (locals ++ Γ) ctx (.port j 1)
    else
      headKept g i j e = true ∧
      let (v,next) := rawMove g key e ctx
      match v with
      | .abstraction n => Core g key i j Γ argFuel argCtx k (n :: locals) next (.port n 2)
      | .application f a => Core g key i j Γ argFuel argCtx k locals next f ∧
          Core g key i j Γ argFuel argCtx k locals next a
      | .follow q => Core g key i j Γ argFuel argCtx k locals next q
      | _ => True

instance coreDecidable [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat)
    (Γ : List Nat) (argFuel : Nat) (argCtx) (fuel : Nat) (locals) (ctx) (e) :
    Decidable (Core g key i j Γ argFuel argCtx fuel locals ctx e) := by
  induction fuel generalizing locals ctx e with
  | zero => exact .isTrue trivial
  | succ k ih =>
    letI : ∀ ls c e, Decidable (Core g key i j Γ argFuel argCtx k ls c e) := ih
    dsimp only [Core]
    split
    · infer_instance
    · cases (rawMove g key e ctx).1 <;> dsimp only <;> infer_instance

/-- Unlike a supplied survival predicate, all erased guards are proved
from the actual active wiring and one successful outside operand read. -/
theorem core_supported [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (nonidentity : ¬ g.HasWire (.port i 1) (.port i 2))
    (operand : rawRead g key argFuel Γ argCtx (.port j 1) = some a) (fresh : i ∉ Γ)
    (core : Core g key i j Γ argFuel argCtx fuel locals ctx e) :
    Supported g key i j Γ argFuel argCtx fuel locals ctx e := by
  induction fuel generalizing locals ctx e with
  | zero => trivial
  | succ k ih =>
    by_cases cut : isCut g key i Γ locals ctx e = true
    · simp only [Core,Supported,if_pos cut] at core ⊢
      exact ⟨binder_use_away wf live nonidentity operand fresh (cut_wire cut),core⟩
    · simp only [Core,Supported,if_neg cut] at core ⊢
      refine ⟨core.1,?_⟩
      have children := NativeKeyedBetaBody.children_away (key := key) (ctx := ctx) core.1
      obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      have rest := core.2
      cases v <;> simp only [step,NativeReadCorridorTransfer.Children] at children rest ⊢
      all_goals first
        | exact ⟨children,ih rest⟩
        | exact ⟨⟨children.1,ih rest.1⟩,⟨children.2,ih rest.2⟩⟩
        | trivial

/-- Connect the inferred guards to the actual installed beta seam. -/
theorem firing_body
    (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (nonidentity : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (operand : rawRead r.net (NativeRetainedFanNames.labelKey r) argFuel Γ argCtx (.port f.negativeId 1) = some a)
    (fresh : f.positiveId ∉ Γ)
    (core : Core r.net (NativeRetainedFanNames.labelKey r) f.positiveId f.negativeId Γ argFuel argCtx fuel [] ctx (.port f.positiveId 2))
    (hit : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel (f.positiveId :: Γ) ctx (.port f.positiveId 2) = some b)
    (result : r.net.HasWire (.port f.negativeId 2) e') (away : e'.away f.positiveId f.negativeId) :
    ∃ outFuel, rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel Γ ctx e' = some (b.instantiate a) := by
  have live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .app := by
    cases fire with
    | @fire i j p n rhs live rule =>
      obtain rfl := congrArg Action.positive beta
      obtain rfl := congrArg Action.negative beta
      exact live
  exact NativeKeyedBetaBody.firing_body_instantiate wf fire beta operand
    (core_supported wf live nonidentity operand fresh core) hit (body_notCut nonidentity) result away

end S8S10.PortOrigin.NativeKeyedUseSurvival
