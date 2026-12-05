import S8S10.NativeSemanticLexical
import S8S10.NativeBetaScopeHistory
import S8S10.NativeKeyedHistorySupport

namespace S8S10.PortOrigin.NativeOrdinaryLexicalAncestry
open DemandTransparentRead (view readAt)
open NativeBetaScopeHistory (Ancestors)
open NativeSemanticLexical (Tree)
open NativeKeyedBodyHeads (Descends)
open NativeBalancedFanRead (rawMove)

/-- Reuse actual finite ordinary ancestor observations. Freshness at each
new lambda is proved by the existing same-cursor size argument; follow
edges decrease fuel, so no false strict tree-size claim is needed there. -/
theorem of_read (hit : readAt g fuel env e = some t) (distinct : env.Nodup)
    (ancestors : Ancestors g env t.treeSize) : Tree g env e t := by
  induction fuel generalizing env e t with
  | zero => contradiction
  | succ k ih =>
    cases layer : view g e <;> simp only [readAt,layer] at hit
    case stuck => contradiction
    case binder n =>
      obtain ⟨idx,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact .var layer distinct (List.getElem?_eq_some_iff.mpr
        ⟨idx.isLt,(List.finIdxOf?_eq_some_iff.mp found).1⟩)
    case abstraction n =>
      obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp hit
      have fresh := NativeBetaScopeHistory.lambda_fresh ancestors body
      have smaller : b.treeSize ≤ (Term.lam b).treeSize := by simp [Term.treeSize]
      exact .lam layer (ih body (List.nodup_cons.mpr ⟨fresh,distinct⟩)
        ((ancestors.mono smaller).push body))
    case application f a =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      exact .app layer
        (ih left distinct (ancestors.mono (by simp only [Term.treeSize]; omega)))
        (ih right distinct (ancestors.mono (by simp only [Term.treeSize]; omega)))
    case follow q => exact .follow layer (ih hit distinct ancestors)

/-- Empty initial scope discharges both lexical premises automatically.
This works in any old graph; it does not require compiler SyntaxAt. -/
theorem of_root (hit : readAt g fuel [] e = some t) : Tree g [] e t :=
  of_read hit (by simp) Ancestors.nil

/-- Every actual keyed descendant of a successful ordinary root receives
its exact lexical Tree. No local read or ancestor certificate is supplied. -/
theorem at_descendant [DecidableEq K] {key : Nat → Tag → K}
    (hit : readAt g fuel [] root = some t)
    (path : Descends (rawMove g key) [] ctx root env other q) : ∃ u, Tree g env q u :=
  NativeSemanticLexical.descendant (of_root hit) path

/-- Actual mixed beta/shape-preserving histories from any closed compiler
input now supply the entire lexical Tree, not just ordinary readability.
Logical beta count is the existing development count, not physical length. -/
theorem compiled (closed : source.Closed)
    (run : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (allowed : ∀ f ∈ fs, NativeKeyedHistorySupport.Allowed f) :
    ∃ count t, Schedule.Steps Term.Beta count source t ∧ Tree r.net [] (.pin 0) t := by
  obtain ⟨count,t,steps,k,hit⟩ := NativeKeyedHistorySupport.compiled closed run allowed
  exact ⟨count,t,steps,of_root hit⟩

theorem compiled_local [DecidableEq K] (key : Nat → Tag → K) (closed : source.Closed)
    (run : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (allowed : ∀ f ∈ fs, NativeKeyedHistorySupport.Allowed f)
    (path : Descends (rawMove r.net key) [] ctx (.pin 0) env other q) :
    ∃ u, Tree r.net env q u := by
  obtain ⟨_,_,_,tree⟩ := compiled closed run allowed
  exact NativeSemanticLexical.descendant tree path

end S8S10.PortOrigin.NativeOrdinaryLexicalAncestry
