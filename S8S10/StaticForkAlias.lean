import S8S10.ErasedOmegaTraceRead
import S8S10.SourceReadMachine

namespace S8S10.PortOrigin.StaticForkAlias

open ErasedOmegaCertificate (source closed)
open ErasedOmegaWindows (Contact state placement inArgument)
open SourceReadMachine (Fires)

abbrev StaticKey := Source.Addr × Source.Addr

/-- Project the actual principal request to its original binder and fork cut. -/
def staticKey (r : RefState) (id : Nat) : Option StaticKey :=
  (FrontCopyFanHistory.requestAt r id).map fun d => (ResidualRequests.originalBinder d.owner, d.base.cut)

def sharedKey : StaticKey := ([.arg,.arg], [.arg,.arg,.body,.arg])

set_option maxRecDepth 100000 in
theorem same_keys (c : Contact) :
    staticKey c.atState c.pos = some sharedKey ∧ staticKey c.atState c.neg = some sharedKey := by
  cases c <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The complete run on the erasing application has a source table for every
    fan firing. A single step of source search suffices throughout. -/
theorem strict_trace : Schedule.Trace (Fires source) ErasedOmegaTraceRead.frames
    (refInit placement source) ErasedOmegaTraceRead.terminalState := by
  apply (SourceReadMachine.trace_iff closed (.nil (s := refInit placement source))).mpr
  exact ⟨ErasedOmegaTraceRead.path,1,by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem strict_prefix (c : Contact) : Schedule.Trace (Fires source) c.atState.past.reverse
    (refInit placement source) c.atState := by
  obtain ⟨fs,tr,_⟩ := (ErasedOmegaWindows.reached c).labels
  have names : c.atState.past.reverse = fs := by
    simp [FixedReference.past_of_trace tr,refInit]
  apply (SourceReadMachine.trace_iff closed (.nil (s := refInit placement source))).mpr
  exact ⟨names ▸ tr,1,by cases c <;> decide +kernel⟩

theorem live (c : Contact) : HistoryOracle.LiveFan c.atState c.pos c.neg := by
  obtain ⟨f,step,ids,bit,_⟩ := ErasedOmegaWindows.scheduled c
  simpa [(Prod.mk.inj ids).1,(Prod.mk.inj ids).2] using SourcePrefixReplay.fan_active step bit

theorem window (c : Contact) : ∃ rows,
    SourceBindingAgreement.Read source c.atState c.pos c.neg inArgument rows ∧
      BindingChoice.select rows = some c.bit :=
  (SourceBindingAgreement.read_iff (RefState.source_of_steps closed (ErasedOmegaWindows.reached c))).mpr
    (Or.inl (ErasedOmegaWindows.argument_window c))

/-- At depths 18, 19 and 20 the source script contracting the argument
    yields a complete table. Its unique binding-preserving choice is
    respectively COMM, ANN and ANN, and the driver takes that firing. -/
theorem certified (c : Contact) :
    ∃ rows, SourceBindingAgreement.Read source c.atState c.pos c.neg inArgument rows ∧
      (∀ b, PreservesBinding (BindingChoice.binding rows) b ↔ b = c.bit) ∧
      ∃ f, Fires source c.atState f (state (c.depth+1)) ∧
        (f.positiveId,f.negativeId) = (c.pos,c.neg) ∧ f.action.pairing = some c.bit := by
  obtain ⟨rows,read,pick⟩ := window c
  obtain ⟨f,edge,ids,bit,_⟩ := ErasedOmegaWindows.scheduled c
  refine ⟨rows,read,((BindingChoice.select_eq_some_iff ..).mp pick).2,f,?_,ids,bit⟩
  apply SourceReadMachine.of_justified edge
  intro b charged
  obtain rfl := Option.some.inj (bit.symm.trans charged)
  exact (Prod.mk.inj ids).1.symm ▸ (Prod.mk.inj ids).2.symm ▸ ⟨inArgument,rows,read,pick⟩

/-- Even on this one closed input and placement, no function of the two
    ordered static keys can choose a binding-preserving patch at every
    certified contact. -/
theorem no_static_rule (choose : Option StaticKey → Option StaticKey → Bool) :
    ¬ ∀ c : Contact, choose (staticKey c.atState c.pos) (staticKey c.atState c.neg) = c.bit := by
  intro correct
  have comm := correct .comm
  have ann := correct .firstAnn
  rw [(same_keys .comm).1,(same_keys .comm).2] at comm
  rw [(same_keys .firstAnn).1,(same_keys .firstAnn).2] at ann
  exact Bool.noConfusion (comm.symm.trans ann)

end S8S10.PortOrigin.StaticForkAlias
