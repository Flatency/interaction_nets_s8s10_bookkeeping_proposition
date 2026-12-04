import S8S10.ReturnCutCompatibility
import S8S10.BinderReferenceCalls

namespace S8S10.PortOrigin.ReturnInputExamples

open Source (Addr)
open SourceReportSchedules (Selects reader)
open SourceTableSemantics (Justifies Fires)
open FiniteSourceHistory (initial run)
open BinderReturnReference (reports returns)

namespace Looping
open AmbientCaptureReturn (looping)
open LoopingCaptureSite (site key)
open CaptureBodyReturn (cut other cells focus)

theorem closed : looping.Closed := by
  simp [looping,AmbientCaptureReturn.input,CaptureBodyReturn.payload,CaptureBodyReturn.obj,
    ReferenceExamples.omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

private theorem input : Readback.graphInput? (graphOf site.initialNet) = some looping :=
  ReachableSourceReference.source_on_trace (r := LoopingCaptureSite.seed)
    (Readback.graphInput_compile (fun _ => true) closed) (LoopingCaptureSite.exposed (reader reports)).1

/-- A finite delay in the independent looping argument preserves the complete
    return report, including the two captured occurrences on the diagonal. -/
theorem delayed (n : Nat) :
    returns looping site.initialNet key (List.replicate n other ++ [cut]) cells := by
  obtain ⟨k,id,rd⟩ := LoopingCaptureSite.report n
  cases Option.some.inj (LoopingCaptureSite.named.symm.trans id)
  exact (BinderReturnReference.return_iff closed).mpr (.inl (.inl rd))

private def firstCut := (InputGraphSocketBindings.exposure looping site.initialNet key).get (by decide +kernel)
private abbrev commonRows := LampingSourceTableReader.markings firstCut.next (firstCut.ports.rows looping firstCut.next)

private theorem common_report : InputGraphSocketBindings.computed looping site.initialNet key [cut] commonRows := by
  apply (InputGraphSocketBindings.reports_iff closed).mpr
  refine ⟨firstCut,(Option.some_get _).symm,?_,rfl⟩
  decide +kernel

/-- Both graph readers actually report on the same one-beta source script.
    The address observations in each table select ANN. -/
theorem overlap : ∃ w, InputGraphSocketBindings.computed looping site.initialNet key [cut] w ∧
    BindingChoice.select w = some true ∧ returns looping site.initialNet key [cut] cells ∧
    BindingChoice.select cells = some true := by
  have hit : InputGraphSocketBindings.exposure looping site.initialNet key = some firstCut := (Option.some_get _).symm
  refine ⟨_,common_report,(InputGraphSocketBindings.select_marks ..).trans
    ((ReturnCutCompatibility.select_eq closed input LoopingCaptureSite.found hit).trans ?_),delayed 0,CaptureBodyReturn.picks⟩
  decide +kernel

/-- The two distinct copies of the captured variable both keep the input's
    enclosing binder. Each reader places them on separate diagonal cells. -/
theorem diagonal_captures (n : Nat) (b : Bool) :
    ∃ old new, InputGraphSocketBindings.computed looping site.initialNet key [cut] old ∧
      returns looping site.initialNet key (List.replicate n other ++ [cut]) new ∧
      (CaptureBodyReturn.zWire false).1 ≠ (CaptureBodyReturn.zWire true).1 ∧
      ∀ w ∈ [old,new], ((CaptureBodyReturn.zWire b).1,CaptureBodyReturn.enclosing) ∈ (w b b).getD [] ∧
        w b (!b) = some [] := by
  refine ⟨commonRows,cells,common_report,delayed n,CaptureBodyReturn.captured.1,?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | h
  · cases b <;> decide +kernel
  · cases List.mem_singleton.mp h
    cases b <;> decide +kernel

/-- Any native history with these two producers and initial graph permits
    exactly ANN. This uses the exposed return and its local address groups. -/
theorem all_histories (named : ProducerBindingTransport.key r p n = some key)
    (base : r.initialNet = site.initialNet) : Justifies (reader reports) looping r p n d ↔ d = true := by
  rw [SharedInputGraphSpec.named _ named,base,ReturnCutCompatibility.choices closed input LoopingCaptureSite.found]
  have seen := (ReturnPortAgreement.exposed_iff closed LoopingCaptureSite.found).mpr ⟨_,_,delayed 0⟩
  have mask : BindingChoice.select (ReturnPortAgreement.cells focus) = some true := by decide +kernel
  simp [seen,mask,eq_comm]

theorem waiting : (∀ v, ¬ looping.NormalFormOf v) ∧
    Schedule.Trace (Fires (reader reports) looping) LoopingCaptureSite.prefix_.1 LoopingCaptureSite.seed site ∧
    LoopingCaptureSite.prefix_.1.length = 12 ∧ TraceSourceJoin.contacts [] LoopingCaptureSite.prefix_.1 = [] ∧
    HistoryOracle.LiveFan site 38 34 ∧ ∀ d, Justifies (reader reports) looping site 38 34 d ↔ d = true := by
  obtain ⟨tr,live,len,noFan⟩ := LoopingCaptureSite.exposed (reader reports)
  exact ⟨AmbientCaptureReturn.no_nf,tr,len,noFan,live,fun _ => all_histories LoopingCaptureSite.named rfl⟩

end Looping

namespace Later
open IdentityCallerSites (term cut named site pos neg)

/-- The only initial beta is the identity call. On both waiting pairs the
    common-cut reader is silent, and the second beta supplies a return report. -/
theorem two_steps (i : Bool) :
    InputGraphSocketBindings.exposure term site.initialNet (named i) = none ∧
    FiniteSourceHistory.redexAddresses (initial term) = [cut ++ [.fn]] ∧
    returns term site.initialNet (named i) [cut ++ [.fn],cut] (IdentityCallerSites.rows i) ∧
    BindingChoice.select (IdentityCallerSites.rows i) = some true := by
  obtain ⟨k,h,rd⟩ := IdentityCallerSites.report i
  cases Option.some.inj ((IdentityCallerSites.name i).symm.trans h)
  refine ⟨Option.isNone_iff_eq_none.mp ?_,by decide +kernel,.inl (.inr rd),?_⟩ <;> cases i <;> decide +kernel

/-- No reader in the full union can produce even an undecided table in
    zero or one source step at either of the two later-only sites. -/
theorem requires_two (i : Bool) (rd : reports term site.initialNet (named i) xs w) : 2 ≤ xs.length := by
  apply Classical.byContradiction
  intro short
  rcases (BinderReferenceCalls.Returns.exact_rows i).mp rd with (old | ident) | aff
  · obtain ⟨⟨f,atF,win⟩,_⟩ := old
    have found : MultiOwnerBodyReturn.fromKey term site.initialNet (named i) = some (IdentityCallerSites.raw i) :=
      (Option.some_get _).symm
    cases Option.some.inj (atF.symm.trans found)
    exact IdentityCallerSites.no_raw_window i win
  · obtain ⟨p,s,dec,ran,obs⟩ := ident
    have ticket : IdentityCallerWindow.ticket term site.initialNet (named i) = some (IdentityCallerSites.w i) :=
      (Option.some_get _).symm
    simp only [IdentityCallerWindow.decode,ticket,Option.map_some,Option.some.injEq] at dec
    subst p
    change VariablePortReference.observe? (IdentityCallerSites.domain i) s = some w at obs
    cases xs with
    | nil =>
      cases ran
      have missing : (VariablePortReference.observe? (IdentityCallerSites.domain i) (initial term)).isNone := by
        cases i <;> decide +kernel
      rw [Option.isNone_iff_eq_none.mp missing] at obs
      contradiction
    | cons p ps =>
      cases ps with
      | cons => simp at short
      | nil =>
        obtain ⟨u,fire,done⟩ := Option.bind_eq_some_iff.mp ran
        cases done
        have legal := FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,fire⟩
        rw [(two_steps i).2.1,List.mem_singleton] at legal
        subst p
        let mid := (FiniteSourceHistory.step (initial term) (cut ++ [.fn])).get (by decide +kernel)
        have next : FiniteSourceHistory.step (initial term) (cut ++ [.fn]) = some mid := (Option.some_get _).symm
        rw [Option.some.inj (fire.symm.trans next)] at obs
        have missing : (VariablePortReference.observe? (IdentityCallerSites.domain i) mid).isNone := by
          cases i <;> decide +kernel
        rw [Option.isNone_iff_eq_none.mp missing] at obs
        contradiction
  · obtain ⟨f,pre,s,c,u,rest,z,atF,_,ran,hit,rfl,_⟩ := aff
    have found : MultiOwnerBodyReturn.fromKey term site.initialNet (named i) = some (IdentityCallerSites.raw i) :=
      (Option.some_get _).symm
    cases Option.some.inj (atF.symm.trans found)
    cases pre with
    | cons => simp at short
    | nil =>
      cases ran
      have missing : (AffineReturnPorts.expose (IdentityCallerSites.raw i) (initial term)).isNone := by
        cases i <;> decide +kernel
      rw [Option.isNone_iff_eq_none.mp missing] at hit
      contradiction

theorem waiting : term.Closed ∧
    Schedule.Trace (Fires (reader reports) term) IdentityCallerSites.prefix_.1 IdentityCallerSites.seed site ∧
    IdentityCallerSites.prefix_.1.length = 17 ∧ TraceSourceJoin.contacts [] IdentityCallerSites.prefix_.1 = [] ∧
    ∀ i, HistoryOracle.LiveFan site (pos i) (neg i) ∧
      ∀ d, Justifies (reader reports) term site (pos i) (neg i) d ↔ d = true :=
  ⟨IdentityCallerSites.closed,BinderReferenceCalls.Returns.waiting⟩

end Later
end S8S10.PortOrigin.ReturnInputExamples
