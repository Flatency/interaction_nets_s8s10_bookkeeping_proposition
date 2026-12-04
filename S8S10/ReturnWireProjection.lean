import S8S10.ReturnPortAgreement

namespace S8S10.PortOrigin.ReturnWireProjection

open FiniteSourceHistory (run initial)
open VariablePortReference (Ports)
open ProducerBindingTransport (Key)
open BindingChoice (select)
open LampingCheckpointWires (seed after)
open LampingProjection (encode AccessBinds)
open BinderReturnReference (returns)

/-- What the native return sockets carry on this script. The conditions
    identify variable occurrences and copy events, before querying a binder. -/
def Domain (t : Term) (g : Net Tag) (k : Key) (xs : List Source.Addr) (p : Ports) : Prop :=
  (∃ f, MultiOwnerBodyReturn.fromKey t g k = some f ∧ MultiOwnerBodyReturn.HasWindow t f ∧
    MultiOwnerBodyReturn.ports f = p) ∨
  IdentityCallerWindow.decode t g k = some p ∨
  ∃ f pre s c u rest, MultiOwnerBodyReturn.fromKey t g k = some f ∧
    AffineOccurrenceTransport.affine t pre = true ∧ run (initial t) pre = some s ∧
    AffineReturnPorts.expose f s = some (c,u) ∧ xs = pre ++ c :: rest ∧ AffineReturnPorts.ports f s = p

/-- One existing upstream-graph wire reader suffices for all three port
    domains. Equivalence preserves the script and the entire ordered table. -/
theorem graph_iff : returns t g k xs w ↔ ∃ p, Domain t g k xs p ∧
    LampingCheckpointWires.reports (fun _ _ _ => some p) t g k xs w := by
  constructor
  · rintro ((⟨⟨f,key,win⟩,⟨p,u,dec,run_,more⟩⟩ | ⟨p,u,dec,run_,more⟩) |
      ⟨f,pre,s,c,u,rest,key,aff,ran,ex,script,obs⟩)
    · have eq : MultiOwnerBodyReturn.ports f = p := by simpa [MultiOwnerBodyReturn.decode,key] using dec
      exact ⟨p,Or.inl ⟨f,key,win,eq⟩,p,u,rfl,run_,more⟩
    · exact ⟨p,Or.inr (Or.inl dec),p,u,rfl,run_,more⟩
    · exact ⟨_,Or.inr (Or.inr ⟨f,pre,s,c,u,rest,key,aff,ran,ex,script,rfl⟩),obs⟩
  · rintro ⟨p,dom,graph⟩
    rcases dom with ⟨f,key,win,rfl⟩ | dec | ⟨f,pre,s,c,u,rest,key,aff,ran,ex,script,rfl⟩
    · obtain ⟨_,u,eq,ran,more⟩ := graph
      cases eq
      exact Or.inl (Or.inl ⟨⟨f,key,win⟩,_,u,by simp [MultiOwnerBodyReturn.decode,key],ran,more⟩)
    · obtain ⟨_,u,eq,ran,more⟩ := graph
      cases eq
      exact Or.inl (Or.inr ⟨_,u,dec,ran,more⟩)
    · exact Or.inr ⟨f,pre,s,c,u,rest,key,aff,ran,ex,script,graph⟩

/-- Fix an actual upstream trace before choosing the native key, script
    suffix, port or queried binder. Every return report extending the
    resulting source checkpoint has exactly these binding witnesses. -/
theorem projected (ct : t.Closed)
    (G : Lamping.AG.ActualNet (Lamping.AG.Boundary (Lamping.Lambda.Labelled.initLabels (encode t)).erase))
    (tr : Lamping.AG.GraphTrace (Lamping.AG.ActualNet.initial _) G steps) :
    ∃ pre s, run (initial t) pre = some s ∧ ∀ qs u, run s qs = some u →
      ∀ g k w, returns t g k (pre ++ qs) w → ∃ p, Domain t g k (pre ++ qs) p ∧
        ∀ i j x b, (∃ ws, w i j = some ws ∧ (x,b) ∈ ws) ↔ p.contains i j x ∧
          after (seed s (AccessBinds G.net (.inl ()))) s qs x b := by
  obtain ⟨pre,s,ran,wires⟩ := LampingCheckpointWires.projected ct G tr
  refine ⟨pre,s,ran,fun qs u tail g k w rd => ?_⟩
  obtain ⟨p,dom,graph⟩ := graph_iff.mp rd
  obtain ⟨p',v,dec,full_,obs⟩ := (LampingCheckpointWires.reports_iff ct).mp graph
  cases Option.some.inj dec
  rw [FiniteSourceHistory.run_append,ran] at full_
  have eq := Option.some.inj (tail.symm.trans full_)
  cases eq
  obtain ⟨_,rfl⟩ := VariablePortReference.observed obs
  exact ⟨p,dom,fun i j x b => by simpa [VariablePortReference.observe] using wires qs _ tail p i j x b⟩

end S8S10.PortOrigin.ReturnWireProjection
