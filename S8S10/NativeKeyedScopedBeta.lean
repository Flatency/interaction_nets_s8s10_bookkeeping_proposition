import S8S10.NativeKeyedBetaDemandGate
import S8S10.NativeKeyedSyntaxFrontier

/-! Selected-use correctness can be semantic rather than path equality.
All premises refer to the actual old graph. -/
namespace S8S10.PortOrigin.NativeKeyedScopedBeta

open NativeBalancedFanRead (rawMove rawRead)
open NativeKeyedBetaBody (isCut SupportedBy ScopedOperand)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedSyntaxFrontier (BeforeSelection)
open NativeBetaBodySubstitution (headKept)
open Schedule (Steps)
open NativeRetainedFanNames (labelKey)

private theorem append_path
    (first : Descends m env ctx e innerEnv innerCtx q)
    (last : Descends m innerEnv innerCtx q finalEnv finalCtx z) :
    Descends m env ctx e finalEnv finalCtx z := by
  induction first with
  | here => exact last
  | lam mv _ ih => exact .lam mv (ih last)
  | fn mv _ ih => exact .fn mv (ih last)
  | arg mv _ ih => exact .arg mv (ih last)
  | follow mv _ ih => exact .follow mv (ih last)

/-- A diagnostic upper bound: if a successful old body descends back
through a retired APP.result, all reads at the reentered body cursor
with that same stack are strictly smaller, regardless of fuel/scope. -/
theorem reentry_size_lt [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (hit : rawRead g key fuel (locals ++ i::Γ) ctx e = some t)
    (notCut : isCut g key i Γ locals ctx e = false) (lost : ¬ headKept g i j e = true)
    (observed : rawRead g key otherFuel otherEnv ctx (.port i 2) = some u) :
    u.treeSize < t.treeSize := by
  obtain ⟨_,_,_,_,inside,smaller⟩ := NativeKeyedBodyHeads.reentry wf live hit notCut lost
  have same := NativeKeyedReadCursorObstruction.same_size_at_cursor observed inside
  omega

/-- Only actual old reentries and substitutions need witnesses.
At a cut, compute the scoped argument under its actual stack, even
when that changes the itinerary. At reentry, only size is observed. -/
structure Sites [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat)
    (Γ : List Nat) (ctx : FanContext.Context K) (body operand : Term) : Prop where
  reentry : ∀ {locals atCtx e},
    Descends (rawMove g key) (i::Γ) ctx (.port i 2) (locals ++ i::Γ) atCtx e →
    Readback.mate g e = some (.port j 2) →
    ∃ fuel env u, rawRead g key fuel env atCtx (.port i 2) = some u ∧ body.treeSize ≤ u.treeSize
  cut : ∀ {locals atCtx e},
    Descends (rawMove g key) (i::Γ) ctx (.port i 2) (locals ++ i::Γ) atCtx e →
    isCut g key i Γ locals atCtx e = true →
    ScopedOperand g key i j Γ operand locals atCtx

/-- Old exact itineraries provide semantic sites without any new graph
read. This adapter is optional for an alternate-path witness. -/
theorem Sites.of_compatible [DecidableEq K] {key : Nat → Tag → K}
    (body : rawRead g key bodyFuel (i::Γ) ctx (.port i 2) = some b)
    (operand : rawRead g key argFuel Γ ctx (.port j 1) = some a)
    (strong : NativeKeyedBetaDemandGate.Sites g key i j bodyFuel argFuel Γ ctx) :
    Sites g key i j Γ ctx b a := by
  constructor
  · intro _ _ _ path hit
    exact ⟨_,_,b,NativeKeyedBetaBody.compatible_read (strong.reentry path hit) body,Nat.le_refl _⟩
  · intro _ _ _ path cut
    obtain ⟨comp,safe,scope⟩ := strong.cut path cut
    exact ⟨_,safe,NativeKeyedBetaLeaf.rename_read (NativeKeyedBetaScopeDemand.rename_safe scope)
      (NativeKeyedBetaBody.compatible_read comp operand)⟩

theorem supported [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (nonidentity : ¬ g.HasWire (.port i 1) (.port i 2))
    (body : rawRead g key bodyFuel (i::Γ) ctx (.port i 2) = some b)
    (operand : rawRead g key argFuel Γ ctx (.port j 1) = some a) (fresh : i ∉ Γ)
    (sites : Sites g key i j Γ ctx b a) :
    SupportedBy g key i j Γ (ScopedOperand g key i j Γ a) bodyFuel [] ctx (.port i 2) := by
  have go {k locals other e v}
      (path : Descends (rawMove g key) (i::Γ) ctx (.port i 2) (locals ++ i::Γ) other e)
      (outsideFn : e ≠ .port j 0)
      (rd : rawRead g key k (locals ++ i::Γ) other e = some v) :
      SupportedBy g key i j Γ (ScopedOperand g key i j Γ a) k locals other e := by
    induction k generalizing locals other e v with
    | zero => trivial
    | succ k ih =>
      by_cases cut : isCut g key i Γ locals other e = true
      · simp only [SupportedBy,if_pos cut]
        exact ⟨NativeKeyedUseSurvival.binder_use_away wf live nonidentity operand fresh
          (NativeKeyedUseSurvival.cut_wire cut),sites.cut path cut⟩
      · have notCut := Bool.eq_false_iff.mpr cut
        have kept : headKept g i j e = true := by
          by_cases kept : headKept g i j e = true
          · exact kept
          · obtain ⟨location,_⟩ := NativeKeyedBodyHeads.reentry wf live rd notCut kept
            rcases location with invalid|result
            · exact (outsideFn invalid).elim
            · obtain ⟨_,_,_,readAtBody,large⟩ := sites.reentry path result
              obtain ⟨_,v',otherRead,small⟩ := path.read body
              have size := NativeKeyedReadCursorObstruction.same_size_at_cursor rd otherRead
              have lt := reentry_size_lt wf live rd notCut kept readAtBody
              omega
        simp only [SupportedBy,if_neg cut]
        refine ⟨kept,?_⟩
        have kids := NativeKeyedBetaBody.children_away (key := key) (ctx := other) kept
        have outside {p : Endpoint} (away : p.away i j) : p ≠ .port j 0 := by
          rintro rfl
          exact away.2 rfl
        obtain ⟨view,next,mv⟩ : ∃ view next, rawMove g key e other = (view,next) := ⟨_,_,rfl⟩
        cases view <;> simp only [mv,NativeReadCorridorTransfer.Children] at kids ⊢ <;>
          simp only [rawRead,NativeBalancedFanRead.decode.eq_2,mv] at rd
        case neg.abstraction n =>
          obtain ⟨_,child,_⟩ := Option.map_eq_some_iff.mp rd
          exact ⟨kids,ih (locals := n::locals) (append_path path (.lam mv .here)) (outside kids) child⟩
        case neg.application f a =>
          obtain ⟨_,left,rest⟩ := Option.bind_eq_some_iff.mp rd
          obtain ⟨_,right,_⟩ := Option.map_eq_some_iff.mp rest
          exact ⟨⟨kids.1,ih (append_path path (.fn mv .here)) (outside kids.1) left⟩,
            ⟨kids.2,ih (append_path path (.arg mv .here)) (outside kids.2) right⟩⟩
        case neg.follow q =>
          exact ⟨kids,ih (append_path path (.follow mv .here)) (outside kids) rd⟩
  exact go (locals := []) .here (by simp) body

/-- The selected source contraction is at the current subtree root. -/
theorem occurrence_root
    (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (nonidentity : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (entry : r.net.HasWire e (.port f.negativeId 2)) (away : e.away f.positiveId f.negativeId)
    (fresh : f.positiveId ∉ Γ)
    (hit : rawRead r.net (labelKey r) (fuel+2) Γ ctx e = some t)
    (supply : ∀ b a, rawRead r.net (labelKey r) fuel (f.positiveId::Γ) ctx (.port f.positiveId 2) = some b →
      rawRead r.net (labelKey r) (fuel+1) Γ ctx (.port f.negativeId 1) = some a →
      Sites r.net (labelKey r) f.positiveId f.negativeId Γ ctx b a) :
    ∃ b a outFuel, t = .app (.lam b) a ∧
      rawRead s.net (labelKey s) outFuel Γ ctx e = some (b.instantiate a) := by
  have keys := NativeRetainedFanNames.retained_labelKeys fire
  cases fire with
  | @fire i j p n rhs live rule =>
    obtain rfl := congrArg Action.positive beta
    obtain rfl := congrArg Action.negative beta
    rw [IdentityBetaContext.native_patch] at rule
    cases rule
    obtain ⟨b,a,body,arg,root,_⟩ := NativeKeyedBetaLeaf.beta_decompose wf live entry hit
    have cert := supported wf live nonidentity body arg fresh (supply b a body arg)
    have no := NativeKeyedUseSurvival.body_notCut (key := labelKey r) (Γ := Γ) (ctx := ctx) nonidentity
    have kept : headKept r.net i j (.port i 2) = true := by
      cases fuel with
      | zero => contradiction
      | succ k =>
        have h := cert
        rw [SupportedBy] at h
        split at h
        · rename_i yes
          exact (Bool.eq_false_iff.mp no yes).elim
        · exact h.1
    have link := NativeKeyedBetaBody.body_link wf live kept no entry.symm away
    obtain ⟨k,rd⟩ := NativeKeyedBetaBody.read_substitute_scoped wf live keys cert body link
    exact ⟨b,a,k,root,rd⟩

theorem occurrence
    (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (nonidentity : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (entry : r.net.HasWire e (.port f.negativeId 2)) (away : e.away f.positiveId f.negativeId)
    (fresh : f.positiveId ∉ Γ)
    (hit : rawRead r.net (labelKey r) (fuel+2) Γ ctx e = some t)
    (supply : ∀ b a, rawRead r.net (labelKey r) fuel (f.positiveId::Γ) ctx (.port f.positiveId 2) = some b →
      rawRead r.net (labelKey r) (fuel+1) Γ ctx (.port f.negativeId 1) = some a →
      Sites r.net (labelKey r) f.positiveId f.negativeId Γ ctx b a) :
    ∃ u outFuel, rawRead s.net (labelKey s) outFuel Γ ctx e = some u ∧ Term.Beta t u := by
  obtain ⟨b,a,k,rfl,read⟩ := occurrence_root wf fire beta nonidentity entry away fresh hit supply
  exact ⟨_,k,read,.contract _ _⟩

/-- Old data at a selected APP in a bounded root traversal. The
actual local body and operand are exposed by the original read. -/
def AtApp (r : RefState) (i j k : Nat) (env : List Nat) (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) (_ : Endpoint) : Prop :=
  i ∉ env ∧ match k with
  | 0 => False
  | n+1 => ∀ b a, rawRead r.net (labelKey r) n (i::env) ctx (.port i 2) = some b →
      rawRead r.net (labelKey r) (n+1) env ctx (.port j 1) = some a →
      Sites r.net (labelKey r) i j env ctx b a

theorem root_from_frontier (wf : r.net.WellFormed nativeSignature [.neg]) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (nonidentity : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (hit : rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some t)
    (front : NativeKeyedBetaFrontier.FrontierBy r.net (labelKey r) f.positiveId f.negativeId
      (AtApp r f.positiveId f.negativeId) fuel [] ctx (.pin 0)) :
    ∃ u outFuel, Steps Term.Beta (NativeKeyedBetaFrontier.count r.net (labelKey r)
      f.negativeId fuel ctx (.pin 0)) t u ∧ rawRead s.net (labelKey s) outFuel [] ctx (.pin 0) = some u := by
  apply NativeKeyedBetaFrontier.develop_by wf fire beta hit front _ trivial
  intro k env other q v sel away read cert
  cases k with
  | zero => exact (show False from cert.2).elim
  | succ k => exact occurrence wf fire beta nonidentity (PassiveReadNormal.mate_wire sel) away cert.1 read cert.2

/-- On a real shared beta, ask for scoped witnesses only at the selected
outermost occurrences of the old finite root read. This adapter derives
the post-read and counted source development. -/
theorem root_develop (wf : r.net.WellFormed nativeSignature [.neg]) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (nonidentity : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (hit : rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some t)
    (supply : ∀ {env other q k b a},
      BeforeSelection r.net (labelKey r) f.negativeId [] ctx (.pin 0) env other q →
      Readback.mate r.net q = some (.port f.negativeId 2) →
      rawRead r.net (labelKey r) k (f.positiveId::env) other (.port f.positiveId 2) = some b →
      rawRead r.net (labelKey r) (k+1) env other (.port f.negativeId 1) = some a →
      Sites r.net (labelKey r) f.positiveId f.negativeId env other b a) :
    ∃ u outFuel, Steps Term.Beta (NativeKeyedBetaFrontier.count r.net (labelKey r)
      f.negativeId fuel ctx (.pin 0)) t u ∧ rawRead s.net (labelKey s) outFuel [] ctx (.pin 0) = some u := by
  have live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .app := by
    cases fire with
    | @fire i j p n rhs live rule =>
      obtain rfl := congrArg Action.positive beta
      obtain rfl := congrArg Action.negative beta
      exact live
  let P : Nat → List Nat → FanContext.Context _ → Endpoint → Prop := fun _ env other q =>
    f.positiveId ∉ env ∧ BeforeSelection r.net (labelKey r) f.negativeId [] ctx (.pin 0) env other q
  have go {k env other q} (path : BeforeSelection r.net (labelKey r) f.negativeId [] ctx (.pin 0) env other q)
      (ext : NativeKeyedFrontierInference.Exterior r.net (labelKey r)
        f.positiveId f.negativeId k env other q) :
      NativeKeyedBetaFrontier.FrontierBy r.net (labelKey r) f.positiveId f.negativeId P k env other q := by
    induction k generalizing env other q with
    | zero => trivial
    | succ k ih =>
      by_cases atApp : Readback.mate r.net q = some (.port f.negativeId 2)
      · simp only [NativeKeyedBetaFrontier.FrontierBy,if_pos atApp,P]
        exact ⟨ext.2.1,path⟩
      · have tail := ext.2.2
        simp only [if_neg atApp] at tail
        simp only [NativeKeyedBetaFrontier.FrontierBy,if_neg atApp]
        refine ⟨tail.1,?_⟩
        have next := tail.2
        obtain ⟨v,st,step⟩ : ∃ v st, rawMove r.net (labelKey r) q other = (v,st) := ⟨_,_,rfl⟩
        cases v <;> simp only [step] at next ⊢
        case neg.abstraction => exact ih (path.append (.lam atApp step .here)) next
        case neg.application => exact ⟨ih (path.append (.fn atApp step .here)) next.1,
          ih (path.append (.arg atApp step .here)) next.2⟩
        case neg.follow => exact ih (path.append (.follow atApp step .here)) next
        all_goals trivial
  apply NativeKeyedBetaFrontier.develop_by wf fire beta hit
    (go .here (NativeKeyedFrontierInference.root_exterior wf live hit)) _ trivial
  intro k env other q v atApp away read evidence
  cases k with
  | zero =>
    have tag := ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.2.1
    simp [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,atApp,tag,
      NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify,NativeBalancedFanRead.decode.eq_1] at read
  | succ k =>
    exact occurrence wf fire beta nonidentity (PassiveReadNormal.mate_wire atApp) away evidence.1 read
      (fun _ _ body arg => supply evidence.2 atApp body arg)

end S8S10.PortOrigin.NativeKeyedScopedBeta
