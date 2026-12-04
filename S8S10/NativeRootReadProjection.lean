import S8S10.RootComponentWiring
import S8S10.NativeOrdinaryComponentRead

namespace S8S10.PortOrigin.NativeRootReadProjection

open RootComponentProjection LampingReadbackConstruction
open NativeOrdinaryComponentRead (nodeTag classify)

private theorem tag_at (key : Nat → Tag → K) (vis : n ∈ names g) :
    nodeTag (part g key) (index (names g) n) = Readback.label g n := by
  simp only [nodeTag,row_at key vis,Option.bind_some,row,label_mark]
  cases Readback.label g n <;> rfl

private def Children (g : Net Tag) : Readback.View → Prop
  | .abstraction n => Visible g (.port n 2)
  | .application f a => Visible g f ∧ Visible g a
  | .follow e => Visible g e
  | _ => True

private theorem layer (wf : g.WellFormed nativeSignature [pol]) (key : Nat → Tag → K) (vis : Visible g e) :
    NativeOrdinaryComponentRead.view (part g key) (renameEndpoint (index (names g)) e) =
      (DemandTransparentRead.view g e).rename (index (names g)) ∧ Children g (DemandTransparentRead.view g e) := by
  rw [NativeOrdinaryComponentRead.native_view]
  simp only [NativeOrdinaryComponentRead.view,neighbor wf key vis]
  cases eq : Readback.mate g e with
  | none => exact ⟨rfl,True.intro⟩
  | some other =>
    cases other with
    | pin => exact ⟨rfl,True.intro⟩
    | port n s =>
      obtain ⟨seen,le⟩ := target_visible wf vis eq
      have small : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      simp only [Option.map_some,renameEndpoint,tag_at key seen]
      cases Readback.label g n with
      | none => rcases small with rfl | rfl | rfl <;> exact ⟨rfl,True.intro⟩
      | some tag =>
        cases tag <;> rcases small with rfl | rfl | rfl <;>
          exact ⟨rfl,by simp [classify,Children,Visible,seen]⟩

/-- Cropping to the root component and renumbering every lexical binder
    preserves the entire bounded native computation, including failure. -/
theorem readAt (wf : g.WellFormed nativeSignature [pol]) (key : Nat → Tag → K) (k : Nat)
    (env : List Nat) (vis : Visible g e) :
    NativeOrdinaryComponentRead.readAt (part g key) k (env.map (index (names g)))
      (renameEndpoint (index (names g)) e) = DemandTransparentRead.readAt g k env e := by
  induction k generalizing env e with
  | zero => rfl
  | succ k ih =>
    obtain ⟨same,children⟩ := layer wf key vis
    simp only [NativeOrdinaryComponentRead.readAt,DemandTransparentRead.readAt,same]
    cases v : DemandTransparentRead.view g e <;> rw [v] at children
    case stuck => rfl
    case binder n =>
      have eq := congrArg (Option.map Term.var)
        (Readback.idx_rename (f := index (names g)) (fun h => index_injective (names g) h) env n)
      simpa only [Readback.View.rename,List.idxOf?_eq_map_finIdxOf?_val,Option.map_map,Function.comp_def] using eq
    case abstraction n =>
      exact congrArg (Option.map Term.lam) (ih (e := .port n 2) (n :: env) children)
    case application f a =>
      simp only [Readback.View.rename,ih env children.1,ih env children.2]
    case follow n => exact ih env children

/-- The original native computation is sufficient to execute Flatency's
    scanner at width zero. Keys may be assigned arbitrarily in this theorem:
    an ordinary successful traversal never asks a positive fan for a branch. -/
theorem machine [DecidableEq K] (wf : g.WellFormed nativeSignature [pol]) (key : Nat → Tag → K)
    (ordinary : DemandTransparentRead.ReadsRoot g v) :
    ∃ j, (Lamping.AG.Readback.ExecutableNet.ofNet ((part g key).asNet (RootComponentProjection.checked wf key))).runFuel () j =
      .done (LampingProjection.encode v) := by
  obtain ⟨k,h⟩ := ordinary
  exact NativeOrdinaryComponentRead.component (part g key) _ ((readAt wf key k [] (e := .pin 0) rfl).trans h)

end S8S10.PortOrigin.NativeRootReadProjection
