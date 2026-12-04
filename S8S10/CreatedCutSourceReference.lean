import S8S10.LampingResidualCutReader
import S8S10.LampingRepeatedWindowAudit
import S8S10.CreatedCutLinearBindings
import S8S10.ReachableSourceReference

namespace S8S10.PortOrigin.CreatedCutSourceReference

open Lamping
open CreatedCutSocketExample (term name otherName closed)
open ProducerBindingTransport (key)
open LampingResidualCutReader (combined)
open LampingSourceTableReader (withCommonCut)
open SourceTableSemantics (Fires Justifies)
open FrontCopyFanHistory (compareRequests)
open Schedule (Trace Steps Unlabelled MaximalRun)
open ReachableSourceReference (Determined Represents closedInputs)
open LastCopyEagerContact (Contact)

private abbrev seed := refInit OpenLampingSockets.place term

private def audit (last : Bool) := LampingRebasedHistory.auditHistory term seed.net (otherName last) 7
  (LampingRepeatedWindowAudit.check term seed.net (otherName last) last)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked (last : Bool) : audit last = true := by cases last <;> decide +kernel

private theorem producer {last : Bool} (pre : Steps (RefStep o) k seed r)
    (id_ : key r p n = some (otherName last)) :
    Justifies LampingSourceTableReader.reader term r p n b ↔ b = last := by
  have base := RefState.initialNet_of_steps pre
  rw [LampingSourceTableReader.justifies_iff closed]
  constructor
  · rintro ⟨xs,u,view,sel⟩
    exact LampingRepeatedWindowAudit.of_audit (t := term) (g := seed.net) (key := otherName last)
      (fuel := 7) (bit := last) (checked last) base id_ view sel
  · intro eq
    subst b
    have hit : ((LampingRebasedHistory.resume term [[.fn]] [] seed.net (otherName last)).bind fun st =>
        BindingChoice.select (st.cells seed.net (otherName last))) = some last := by cases last <;> decide +kernel
    obtain ⟨st,ran,sel⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨u,view⟩ := (LampingContactAgreement.endpoint_exists closed).mp
      (show LampingRebasedHistory.AtContact term r p n (st.cells seed.net (otherName last)) from
        ⟨_,[[.fn]],[],st,id_,CreatedCutSocketExample.identity_prefix,base ▸ ran,
          congrArg (fun net => st.cells net (otherName last)) base⟩)
    exact ⟨_,u,.inl view,sel⟩

/-- The two physical socket pairs require a redex created by the first
    lambda step. The other two pairs admit the rebased producer interpretation. -/
theorem residual (c : Contact) (pre : Steps (RefStep o) k seed r) (id_ : key r p n = some (name c)) :
    (∀ b, ¬ Justifies withCommonCut term r p n b) ∧
    ∀ b, Justifies combined term r p n b ↔ b = true := by
  have base := RefState.initialNet_of_steps pre
  obtain ⟨noWords,noCut⟩ := CreatedCutSocketExample.initial_gap c
  exact ⟨fun _ => LampingResidualCutReader.no_initial_evidence closed id_ (base ▸ noWords) (base ▸ noCut),
    fun _ => LampingResidualCutReader.at_gap closed id_ (base ▸ noWords) (base ▸ noCut)
      (base ▸ (CreatedCutSocketExample.source_certificate c).2)⟩

theorem all_contacts (pre : Steps (RefStep compareRequests) k seed r) (live : HistoryOracle.LiveFan r p n) :
    Justifies combined term r p n b ↔ compareRequests r p n = b := by
  have picked := CreatedCutLinearBindings.all_contacts pre live
  rcases CreatedCutSocketExample.all_contacts pre live with ⟨c,named,old⟩ | ⟨last,named,_⟩
  · have bit := Option.some.inj (picked.symm.trans (LampingLinearContract.keeps old))
    exact ((residual c pre named).2 b).trans (by rw [bit,eq_comm])
  · have bit := Option.some.inj (picked.symm.trans (CreatedCutLinearBindings.determined pre named))
    have noPins := (CreatedCutSocketExample.missing_evidence pre named).1
    rw [LampingResidualCutReader.no_pins_iff closed named noPins,producer pre named,bit,eq_comm]

def input : SourceDecisionView.Inputs := fun A t => A = OpenLampingSockets.place ∧ t = term

theorem represents : Represents combined input compareRequests := by
  apply ReachableSourceReference.represents_of_native
  rintro A t k r p n ⟨rfl,rfl⟩ pre live b
  exact all_contacts pre live

theorem determined : Determined combined input :=
  (ReachableSourceReference.exists_iff (P := input) (fun ⟨_,eq⟩ => eq ▸ closed)).mp ⟨_,represents⟩

/-- Transfer the existing root theorem to the source reader's own maximal
    runs. The implementation of the auxiliary oracle plays no part in
    selecting its native schedules. -/
theorem maximal_read :
    (∃ r, MaximalRun (Unlabelled (Fires combined term)) seed (some (40,r))) ∧
    ∀ {out}, MaximalRun (Unlabelled (Fires combined term)) seed out →
      ∃ r, out = some (40,r) ∧ AmbientCopySpec.reference.denotes r OpenTerminalChoice.intended ∧
        ∀ v, AmbientCopySpec.reference.denotes r v ↔ term.NormalFormOf v := by
  classical
  let meaning := LampingLinearContract.meaning (fun _ _ _ => False)
  let o : Oracle := fun s p n => decide (meaning s p n)
  have ans : Answers meaning o := by intro r p n A t k ct pre live; simp [o]
  have exactRuns : Represents combined input o := by
    rintro A t ⟨rfl,rfl⟩ fs r
    exact (CreatedCutLinearBindings.traces ans).trans (represents ⟨rfl,rfl⟩ fs r)
  have transport {out} := exactRuns.maximal (out := out) (show input OpenLampingSockets.place term from ⟨rfl,rfl⟩)
  obtain ⟨⟨r,halt⟩,all⟩ := CreatedCutLinearBindings.maximal_read ans
  exact ⟨⟨r,transport.mp halt⟩,fun run => all (transport.mpr run)⟩

theorem terminal_result (path : Trace (Fires combined term) fs seed r) (stop : ReferenceCertificate.stopped r.net = true) :
    fs.length = 40 ∧ AmbientCopySpec.reference.denotes r OpenTerminalChoice.intended ∧
      LampingProjection.LampingResult term OpenTerminalChoice.intended := by
  have accepted : input OpenLampingSockets.place term := ⟨rfl,rfl⟩
  have steps := ((represents accepted fs r).mpr path).steps
  have run := (represents.maximal accepted).mp (.finite steps ((ReferenceCertificate.stopped_iff ..).mp stop))
  obtain ⟨s,eq,read,forms⟩ := maximal_read.2 run
  have same : r = s := congrArg Prod.snd (Option.some.inj eq)
  exact ⟨congrArg Prod.fst (Option.some.inj eq),same ▸ read,
    (LampingProjection.lampingResult_iff closed).mpr ((forms _).mp read)⟩

/-- Fifteen native interactions have occurred. The only earlier fan
    choice is supported by a producer window. Thus the old reader reaches
    the missing site under its own rules. -/
theorem strict_gap : ∃ fs r p n, fs.length = 15 ∧ Trace (Fires withCommonCut term) fs seed r ∧
    HistoryOracle.LiveFan r p n ∧ (∀ b, ¬ Justifies withCommonCut term r p n b) ∧
    ∀ b, Justifies combined term r p n b ↔ b = true := by
  let r := Nat.repeat (ReferenceDriver.tick compareRequests) 15 seed
  obtain ⟨k,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 15 seed
  change Steps (RefStep compareRequests) k seed r at pre
  obtain ⟨fs,tr,_⟩ := pre.labels
  have hist : r.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace tr
  have trace : Trace (RefFire compareRequests) r.past.reverse seed r := by simpa only [hist,List.reverse_reverse] using tr
  have checked : (TraceSourceJoin.contacts [] r.past.reverse).all (fun c =>
      key c.state c.positive c.negative == some (otherName false) && !c.answer) = true := by decide +kernel
  have strict := SourceTableSemantics.realize (R := withCommonCut) (t := term) trace (by
    intro c mem
    obtain ⟨named,bit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c mem)
    obtain ⟨_,here⟩ := TraceSourceJoin.reached (.nil (s := seed)) trace c mem
    obtain ⟨ps,rows,read,sel⟩ := (producer here (beq_iff_eq.mp named)).mpr (Bool.not_eq_true' _ |>.mp bit)
    exact ⟨ps,rows,.inl read,sel⟩)
  have live : HistoryOracle.LiveFan r 46 38 := by decide +kernel
  have named : key r 46 38 = some (name .bodyReturn) := by decide +kernel
  exact ⟨r.past.reverse,r,46,38,by decide +kernel,strict,live,residual .bodyReturn pre named⟩

/-- Even a total oracle asked only to choose one permitted patch cannot
    avoid the unsupported contact. Its prefixes are also admitted by the
    extended reader, whose decisions on this input are exact. -/
theorem no_old_selector : ¬ ∃ o, ReachableSourceReference.Admitted withCommonCut input o := by
  rintro ⟨o,within⟩
  have extended : ReachableSourceReference.Admitted combined input o :=
    fun input path => SourceTableSemantics.mono_trace (fun old => .inl old) (within input path)
  have rep : Represents combined input o := represents.of_admitted extended
  obtain ⟨fs,r,p,n,_,path,live,miss,_⟩ := strict_gap
  have allowed : input OpenLampingSockets.place term := ⟨rfl,rfl⟩
  have native := (rep allowed fs r).mpr (SourceTableSemantics.mono_trace (fun old => .inl old) path)
  exact miss _ (ReachableSourceReference.admitted_iff.mp within allowed native.steps live)

theorem no_old_closed_reference : ¬ ∃ o, Represents withCommonCut closedInputs o := by
  rintro ⟨o,rep⟩
  apply no_old_selector
  exact ⟨o,fun ⟨_,eq⟩ path => (rep (eq ▸ closed) _ _).mp path⟩

end S8S10.PortOrigin.CreatedCutSourceReference
