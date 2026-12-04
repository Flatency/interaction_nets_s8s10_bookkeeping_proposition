import S8S10.SourceTraceMeetings
import S8S10.ProducerScheduleCoverage

namespace S8S10.PortOrigin.CheckedNativeContacts

open Schedule (Trace)
open SourceTableSemantics (Justifies Fires)
open CompleteKeySpecification (seed)
open CompleteKeyReference (reader)
open CompleteKeyTraceCoverage (fan Checked)

/-- Certify a native trace from the contact list in firing order. The oracle
    that produced the trace is arbitrary. Only the source reader justifies
    the bits, including exclusion of the opposite one at each occurrence. -/
theorem certify (raw : Trace (RefFire o) fs (refInit A t) z)
    (ok : ∀ c ∈ TraceSourceJoin.contacts [] fs, ∀ b,
      Justifies (reader D) t c.state c.positive c.negative b ↔ c.answer = b) :
    Trace (Fires (reader D) t) fs (refInit A t) z ∧ Checked D A t fs := by
  refine ⟨SourceTableSemantics.realize raw (fun c mem => (ok c mem _).mpr rfl),?_⟩
  intro nm d mem b
  obtain ⟨front,f,tail,r,u,split,prior,step,_,ev⟩ := TotalProducerPolicy.event_in_trace
    (g := compileRoot A t) (base := seed A t) raw mem
  have init_ := RefState.initialNet_of_steps prior.steps
  obtain ⟨ac,id⟩ := (SourceTraceDecisions.event_iff init_).mp ev
  have bit : f.action.pairing = some d := by rw [ac]; rfl
  let c : SourceHistoryJoin.Contact := ⟨r,f.positiveId,f.negativeId,d⟩
  have hc : c ∈ TraceSourceJoin.contacts [] fs := by
    rw [split,ProducerScheduleCoverage.contacts_append]
    apply List.mem_append_right
    have past : front.reverse ++ [] = r.past := (FixedReference.past_of_trace prior).symm
    have net : f.before = r.net := by cases step; rfl
    have state : (⟨f.before,front.reverse ++ []⟩ : RefState) = r := by rw [past,net]
    simp [TraceSourceJoin.contacts,bit,c]
    exact Or.inl (by simpa using state.symm)
  rw [← init_,← CompleteKeyDecisions.at_key id]
  exact ok c hc b

end S8S10.PortOrigin.CheckedNativeContacts
