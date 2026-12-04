import S8S10.IdentityPhysicalSpine
import S8S10.FrontCopyAddressEvents
import S8S10.AmbientAddressRead
import S8S10.PhysicalDriverOutcome

namespace S8S10.PortOrigin.IdentityPhysicalOutcomes

open Schedule (Trace Terminal)
open FrontCopyMachine (machine)
open FrontCopySilentPrefix (Finishes word)
open FrontCopyAddressReplay (image)
open IdentityPhysicalSpine (address compiled fees)
open IdentitySpineDriver (spine)
open IdentitySpineComposition (operandPlacement rotations)
open SourceTableDriverCriterion (DriverSound)

private theorem overhead (k : Nat) (A : Placement) : Cost.work 0 (fees k A) = k + rotations k A := by
  rw [← IdentityPhysicalSpine.length k A]
  unfold fees
  generalize IdentitySpineComposition.actions k A = ls
  induction ls with
  | nil => rfl
  | cons a ls ih => simp only [List.map_cons,List.length_cons,Cost.charge_transient,ih]; omega

/-- An arbitrary competing prefix may contract operand redexes before the
    wrappers. Only unused wrapper charges can be required to bring its
    endpoint to a renamed operand endpoint. No fan action is postponed. -/
theorem align (k : Nat) (A : Placement) (ct : t.Closed)
    (other : Trace (Fire machine) cs (compiled A (spine k t)) y) :
    ∃ u rest delay, Trace (Fire machine) rest (compiled (operandPlacement k A) t) u ∧
      Trace (Fire machine) delay y (image (address k) u) ∧
      ((fees k A) ++ rest).Perm (cs ++ delay) ∧ rest.Sublist cs ∧ delay.Sublist (fees k A) ∧
      word rest = word cs ∧ ∀ depth,
        AmbientCopyObservation.atFuel (image (address k) u) depth = AmbientCopyObservation.atFuel u depth := by
  have wf := FrontCopyMachine.implementation.initialWF A _ (IdentitySpineDriver.closed ct k)
  obtain ⟨u,rest,delay,operand,residual,perm,sub,left,bits⟩ :=
    FrontCopySilentPrefix.align_image ⟨_,rfl,wf⟩
      (FrontCopyMachine.implementation.initialWF (operandPlacement k A) t ct)
      (IdentityPhysicalSpine.address_inj k) (IdentityPhysicalSpine.expose k A ct)
      (fun _ => IdentityPhysicalSpine.silent) other
  exact ⟨u,rest,delay,operand,residual,perm,sub,left,bits,AmbientAddressRead.atFuel (IdentityPhysicalSpine.address_inj k) u⟩

/-- Compare both input records at each actual fan meeting. Only source
    addresses change, and duplicate meetings retain their multiplicity. -/
theorem fan_records (k : Nat) (A : Placement) (ct : t.Closed)
    (other : Trace (ProducerEventDiamond.Edge machine) events (compiled A (spine k t)) y) :
    ∃ es u delay, Trace (ProducerEventDiamond.Edge machine) es (compiled (operandPlacement k A) t) u ∧
      Trace (ProducerEventDiamond.Edge machine) delay y (image (address k) u) ∧
      (delay.map ProducerEventDiamond.Event.charge).Sublist (fees k A) ∧
      ((es.filterMap FrontCopySilentPrefix.fanEvent).map (FrontCopyAddressEvents.rename (address k))) =
        events.filterMap FrontCopySilentPrefix.fanEvent := by
  have wf := FrontCopyMachine.implementation.initialWF A _ (IdentitySpineDriver.closed ct k)
  obtain ⟨pre,es,delay,u,_,paid,operand,residual,_,_,short,both⟩ :=
    FrontCopyAddressEvents.align ⟨_,rfl,wf⟩
      (FrontCopyMachine.implementation.initialWF (operandPlacement k A) t ct)
      (IdentityPhysicalSpine.address_inj k) (IdentityPhysicalSpine.expose k A ct)
      (fun _ => IdentityPhysicalSpine.silent) other
  exact ⟨es,u,delay,operand,residual,paid ▸ short.map _,both⟩

theorem finishes (k : Nat) (A : Placement) (ct : t.Closed) :
    Finishes (compiled A (spine k t)) z n bits ↔ ∃ u m,
      z = image (address k) u ∧ n = k + rotations k A + m ∧ Finishes (compiled (operandPlacement k A) t) u m bits := by
  have wf := FrontCopyMachine.implementation.initialWF A _ (IdentitySpineDriver.closed ct k)
  simpa only [overhead] using FrontCopySilentPrefix.finishes_iff (z := z) (n := n) (bits := bits)
    ⟨_,rfl,wf⟩ (FrontCopyMachine.implementation.initialWF (operandPlacement k A) t ct)
    (IdentityPhysicalSpine.address_inj k) (IdentityPhysicalSpine.expose k A ct) (fun _ => IdentityPhysicalSpine.silent)

/-- Take the terminal-soundness obligation in the main criterion through an
    arbitrary number of identities, in both directions. The operand may
    itself have arbitrary fan meetings, retained superpositions or garbage. -/
theorem driver_iff (k : Nat) (A : Placement) (ct : t.Closed) :
    DriverSound A (spine k t) ↔ DriverSound (operandPlacement k A) t := by
  rw [PhysicalDriverOutcome.driver_iff (IdentitySpineDriver.closed ct k),PhysicalDriverOutcome.driver_iff ct]
  constructor
  · intro sound cs h path terminal
    have rest : Finishes (compiled (operandPlacement k A) t) h (Cost.work 0 cs) (word cs) := ⟨cs,path,terminal,rfl,rfl⟩
    have wrapped := (finishes (z := image (address k) h) (n := k + rotations k A + Cost.work 0 cs) k A ct).mpr
      ⟨h,_,rfl,rfl,rest⟩
    obtain ⟨_,schedule,stopped,_,_⟩ := wrapped
    obtain ⟨v,read,nf⟩ := sound schedule stopped
    exact ⟨v,(AmbientAddressRead.physical (IdentityPhysicalSpine.address_inj k) h v).mp read,
      (IdentitySpineComposition.source_nf k).mp nf⟩
  · intro sound cs z path terminal
    have wrapped : Finishes (compiled A (spine k t)) z (Cost.work 0 cs) (word cs) := ⟨cs,path,terminal,rfl,rfl⟩
    obtain ⟨h,_,rfl,_,_,base,stopped,_,_⟩ := (finishes k A ct).mp wrapped
    obtain ⟨v,read,nf⟩ := sound base stopped
    exact ⟨v,(AmbientAddressRead.physical (IdentityPhysicalSpine.address_inj k) h v).mpr read,
      (IdentitySpineComposition.source_nf k).mpr nf⟩

end S8S10.PortOrigin.IdentityPhysicalOutcomes
