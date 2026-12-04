import S8S10.CopyScopeHistoryExamples
import S8S10.LampingMarkedPortSpec

namespace S8S10.PortOrigin.CopyScopeFamilyReplay

open Lamping
open Source (Addr)
open Development (Marked)
open CopyScopeHistory (Pins Window developed)
open LampingProjection (encode address AccessBinds)
open FiniteSourceHistory (initial run step)
open LampingProducerPorts (Replay)

/-- Use Flatency's replay of a complete finite family history. The same
    marked input pins work in every replay, including rejection of a
    variable paired with a binder from another use. -/
theorem ports {t v : S8S10.Term} (ct : t.Closed) (hist : Lambda.ParallelHistory (encode t) (encode v))
    (full : Lambda.CompleteDerivation hist) (script : hist.derivation.paths.map address = xs)
    (read : developed p t xs out) :
    (∃ g, Replay hist g) ∧
    ∃ (pre : List Addr) (s u : Marked) (cut : Addr) (w : Window p s cut),
      run (initial t) pre = some s ∧ step s cut = some u ∧ xs = pre ++ [cut] ∧ u.erase = v ∧
      out = w.observe u ∧ ∀ g, Replay hist g →
        ∀ i j b m x, b ∈ p.binders.get i → (m,x) ∈ p.variables.get j →
          (AccessBinds g.net (.inl ()) (w.varAt m x) (w.ownerAt b) ↔ m = b) := by
  obtain ⟨z,ran,end_,actual,_⟩ := LampingMarkedPortSpec.complete_history ct hist full
  obtain ⟨pre,s,cut,u,w,before,fire,rfl,rfl⟩ := read
  have same : run (initial t) (pre ++ [cut]) = some u := by simp [FiniteSourceHistory.run_append,before,run,fire]
  have sameZ : z = u := Option.some.inj ((script ▸ ran).symm.trans same)
  rw [sameZ] at end_
  refine ⟨actual,pre,s,u,cut,w,before,fire,rfl,end_,rfl,?_⟩
  intro g rep i j b m x row col
  have matchTerm := (LampingMarkedWireCheck.replay_domain ((LampingProjection.index_scoped t 0).mpr ct) rep).2
  exact w.graph_wire fire (end_.symm ▸ matchTerm) row col

open ThreeCallSourceHistories (wrapped inner partialTerm scope table)
open CopyScopeHistoryExamples (wrapped_closed)

def script (outerFirst : Bool) : List Addr := if outerFirst then [[],[]] else [inner]

private def contracted (b : Bool) :=
  if b then (step partialTerm []).get (by decide) else (step (initial wrapped) inner).get (by decide)

/-- Both source orders used by the native certificate are genuinely
    replayable upstream. Check the second family after the outer beta. -/
theorem complete (b : Bool) :
    ∃ h : Lambda.ParallelHistory (encode wrapped) (encode (contracted b).erase),
      Lambda.CompleteDerivation h ∧ h.derivation.paths.map address = script b := by
  cases b with
  | false =>
    have fire : step (initial wrapped) inner = some (contracted false) := by simp [contracted,Option.some_get]
    have atCut := LampingProjection.beta_at fire
    rw [FiniteSourceHistory.initial_erase] at atCut
    exact ⟨.single (Lambda.singleContraction atCut),.step (.nil _) (LampingProjection.initial_family atCut),rfl⟩
  | true =>
    have first : step (initial wrapped) [] = some partialTerm := (Option.some_get _).symm
    have beta := LampingProjection.beta_at first
    rw [FiniteSourceHistory.initial_erase] at beta
    have fire : step partialTerm [] = some (contracted true) := by simp [contracted,Option.some_get]
    have next := LampingProjection.beta_at fire
    let p := (Lambda.ParallelHistory.nil (encode wrapped)).append (.single (Lambda.singleContraction beta))
    have prior : Lambda.CompleteDerivation p := .step (.nil _) (LampingProjection.initial_family beta)
    let redex : Lambda.RedexOcc (encode partialTerm.erase) := ⟨[],next.redex⟩
    have family := LampingProjection.whole_of_familyAt p redex (members := [[]]) (by rfl) (Lambda.singleContraction next)
    exact ⟨p.append (.single (Lambda.singleContraction next)),.step prior family,rfl⟩

/-- Existential graph witnesses for both orders; no normality or projection
    premise is handed to the caller of this concrete theorem. -/
theorem wrapped_graphs (outerFirst deep : Bool) :
    ∃ (g : AG.ActualNet (AG.Boundary (encode wrapped))) (pre : List Addr) (s u : Marked) (cut : Addr)
      (w : Window (CopyScopeHistory.pins (scope inner deep)) s cut),
      AG.GraphReachable (AG.ActualNet.initial (encode wrapped)) g ∧
      run (initial wrapped) pre = some s ∧ step s cut = some u ∧ script outerFirst = pre ++ [cut] ∧
      table inner deep = w.observe u ∧
      ∀ i j b m x, b ∈ (CopyScopeHistory.pins (scope inner deep)).binders.get i →
        (m,x) ∈ (CopyScopeHistory.pins (scope inner deep)).variables.get j →
          (AccessBinds g.net (.inl ()) (w.varAt m x) (w.ownerAt b) ↔ m = b) := by
  obtain ⟨h,whole,paths⟩ := complete outerFirst
  have read : developed (CopyScopeHistory.pins (scope inner deep)) wrapped (script outerFirst) (table inner deep) := by
    cases outerFirst
    · exact (ThreeCallSourceHistories.two_histories deep).1
    · exact (ThreeCallSourceHistories.two_histories deep).2
  obtain ⟨⟨g,rep⟩,pre,s,u,cut,w,run_,fire,seq,_,out,all⟩ := ports wrapped_closed h whole paths read
  exact ⟨g,pre,s,u,cut,w,(LampingMarkedWireCheck.replay_domain ((LampingProjection.index_scoped _ _).mpr wrapped_closed) rep).1,
    run_,fire,seq,out,all g rep⟩

end S8S10.PortOrigin.CopyScopeFamilyReplay
