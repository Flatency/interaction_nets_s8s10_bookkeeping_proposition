import S8S10.LampingMarkedWireCheck

namespace S8S10.PortOrigin.LampingMarkedPortSpec

open Lamping
open Source (Addr)
open Development (Mark Marked)
open SourceMarkWords (address? code)
open FiniteSourceHistory (initial run)
open LampingProjection (accessBinds_iff AccessBinds encode address)
open LampingProducerPorts (Replay)

/-- Resolve both dynamic marks independently in the specified source snapshot.
    A graph or source lexical test then decides the proposed binding. -/
def Binds (s : Marked) (edge : Addr → Addr → Prop) (use owner : Mark) : Prop :=
  ∃ v b, address? s (code use) = some v ∧ address? s (code owner) = some b ∧ edge v b

/-- The positive and negative auxiliary ports each constrain the marked wire.
    Their interpretation may depend on the S8S10 prefix. This lemma makes no
    claim that such an interpretation is available at every native pair. -/
def Cells (pos neg : Bool → Mark → Mark → Prop) (binding : Mark → Mark → Prop) (i j : Bool) : Prop :=
  ∃ use owner, pos i use owner ∧ neg j use owner ∧ binding use owner

/-- One marked source snapshot works for every actual Lamping realization
    of the requested complete finite history. Equality tests every proposed
    owner and all four cells, including empty cells, before picking a patch.
    Flatency supplies the graph and its lexical interpretation. -/
theorem complete_history {t u : Term} (ct : t.Closed) (h : Lambda.ParallelHistory (encode t) (encode u))
    (whole : Lambda.CompleteDerivation h) :
    ∃ s, run (initial t) (h.derivation.paths.map address) = some s ∧ s.erase = u ∧
      (∃ g, Replay h g) ∧ ∀ g, Replay h g →
        let source := Binds s (fun v b => Source.binderAt s.erase v = some b)
        let graph := Binds s (AccessBinds g.net (.inl ()))
        source = graph ∧ ∀ pos neg, Cells pos neg source = Cells pos neg graph ∧
          ∀ d, PreservesBinding (Cells pos neg source) d ↔ PreservesBinding (Cells pos neg graph) d := by
  obtain ⟨s,ran,terminal⟩ := LampingProjection.replay_history h.derivation.valid
    (s := initial t) (by rw [FiniteSourceHistory.initial_erase])
  have e := LampingProjection.encode_injective terminal
  have cl := (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨g,replayed,_⟩ := LampingProducerPorts.replay cl whole
  refine ⟨s,ran,e,⟨g,replayed⟩,fun other yes => ?_⟩
  have matchesTerm := (LampingMarkedWireCheck.replay_domain cl yes).2
  have eq : (fun v b => Source.binderAt s.erase v = some b) = AccessBinds other.net (.inl ()) :=
    funext fun v => funext fun b => propext (e ▸ (accessBinds_iff _ _ matchesTerm (v := v) (owner := b)).symm)
  dsimp only
  rw [eq]
  exact ⟨rfl,fun _ _ => ⟨rfl,fun _ => Iff.rfl⟩⟩

end S8S10.PortOrigin.LampingMarkedPortSpec
