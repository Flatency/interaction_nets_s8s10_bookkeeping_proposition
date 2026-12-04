import S8S10.LampingAdministrativeBindings
import S8S10.SocketRowLamping

namespace S8S10.PortOrigin.AddressWireTransport

open Source (Addr binderAt subtermAt)
open Development (Mark Marked)
open FiniteSourceHistory (initial run)
open RepeatedSource (markAt)
open LampingCheckpointWires (Wires after seed inputWire)
open VariablePortReference (owner)

/-- Read a transported graph wire at two current syntax addresses.
    A missing syntax occurrence cannot contribute an edge. -/
def atAddress (s : Marked) (w : Wires) (v a : Addr) : Prop :=
  ∃ x b, markAt s v = some x ∧ markAt s a = some b ∧ w x b

private theorem exists_mark (found : subtermAt s.erase p = some u) : ∃ m, markAt s p = some m := by
  rw [CompiledIdentityWindows.erased_subtree] at found
  obtain ⟨sub,loc,_⟩ := Option.map_eq_some_iff.mp found
  cases sub <;> exact ⟨_,by simpa using DynamicBinderPorts.under loc ([] : Addr)⟩

theorem exact_at (ran : run (initial t) ps = some s) (edges : ∀ x b, w x b ↔ owner s x = some b) :
    atAddress s w v a ↔ binderAt s.erase v = some a := by
  constructor
  · rintro ⟨x,b,atV,atA,wire⟩
    obtain ⟨p,q,atP,atQ,lex⟩ := (VariablePortReference.owner_iff ran).mp ((edges ..).mp wire)
    have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)
    have eqV := Option.some.inj ((SourceMarkWords.address_of_read free atP).symm.trans (SourceMarkWords.address_of_read free atV))
    have eqA := Option.some.inj ((SourceMarkWords.address_of_read free atQ).symm.trans (SourceMarkWords.address_of_read free atA))
    simpa only [eqV,eqA] using lex
  · intro lex
    obtain ⟨body,q,eq,lam,leaf⟩ := LexicalSubterm.binder_iff.mp lex
    obtain ⟨b,atA⟩ := exists_mark lam
    have found : subtermAt s.erase v = some (.var (q.count .body)) := by
      rw [eq,LampingProjection.descend lam]; exact leaf
    obtain ⟨x,atV⟩ := exists_mark found
    exact ⟨x,b,atV,atA,(edges ..).mpr ((VariablePortReference.owner_iff ran).mpr ⟨v,a,atV,atA,lex⟩)⟩

theorem input (ct : t.Closed) (ran : run (initial t) ps = some s) :
    atAddress s (after (inputWire t) (initial t) ps) v a ↔ binderAt s.erase v = some a :=
  exact_at ran (fun _ _ => SocketRowLamping.binding ct ran)

open LampingProjection (encode AccessBinds)
open Lamping.AG (Boundary ActualNet GraphTrace)
open Lamping.Lambda.Labelled (initLabels)
open LampingAdministrativeBindings (Administrative)

/-- Recover the entire current lexical binding relation from an actual
    upstream graph, then transport it through any ordinary source suffix.
    The same marked checkpoint serves all continuations and all addresses. -/
theorem projected (ct : t.Closed) {g : ActualNet (Boundary (initLabels (encode t)).erase)}
    (pre : GraphTrace (ActualNet.initial _) g schemas) :
    ∃ ps s, run (initial t) ps = some s ∧ ∀ {h ss}, GraphTrace g h ss → Administrative ss →
      ∀ {ds u}, run s ds = some u → ∀ v a,
        atAddress u (after (seed s (AccessBinds h.net (.inl ()))) s ds) v a ↔ binderAt u.erase v = some a := by
  obtain ⟨_,hist,s,_,ran,_,all_⟩ := LampingAdministrativeBindings.stable_after_prefix ct pre
  refine ⟨_,s,ran,fun tail aux ds u rest v a => ?_⟩
  obtain ⟨_,edges,_⟩ := all_ tail aux
  have end_ : run (initial t) (hist.derivation.paths.map LampingProjection.address ++ ds) = some u := by simp [FiniteSourceHistory.run_append,ran,rest]
  apply exact_at end_
  intro x b
  apply LampingCheckpointWires.after_iff ct ran rest
  intro y z
  simp only [seed,edges,VariablePortReference.owner_iff ran]

end S8S10.PortOrigin.AddressWireTransport
