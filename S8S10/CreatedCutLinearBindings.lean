import S8S10.CreatedCutSocketExample
import S8S10.LampingLinearContract

namespace S8S10.PortOrigin.CreatedCutLinearBindings

open Lamping
open CreatedCutSocketExample (term name otherName closed)
open ProducerBindingTransport (key)
open FrontCopyFanHistory (compareRequests)
open LampingLinearContract (meaning verdict)
open Schedule (Steps Trace MaximalRun)

private abbrev seed := refInit OpenLampingSockets.place term
private def first (g : Net Tag) (pair : ProducerBindingTransport.Key) :=
  LampingLinearPrefix.observe term g pair [.fn] []

/-- The four cells are in left/right order on each native fan. The choice
    is the result of inspecting these cells, including the empty cells. -/
theorem four_cells (last i j : Bool) :
    ((first seed.net (otherName last)).bind fun xs => (xs i j).map List.length) =
      some (if !last || i == j then 1 else 0) := by
  cases last <;> cases i <;> cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate (last : Bool) : LampingLinearPrefix.Certified term seed.net (otherName last) last := by
  have hit : (first seed.net (otherName last)).bind BindingChoice.select = some last := by cases last <;> decide +kernel
  obtain ⟨xs,found,pick⟩ := Option.bind_eq_some_iff.mp hit
  apply LampingLinearPrefix.certify ⟨[.fn],[],CreatedCutSocketExample.identity_prefix,found⟩ pick (fuel := 6)
  cases last <;> decide +kernel

theorem determined (pre : Steps (RefStep o) k seed r) (named : key r p n = some (otherName last)) :
    verdict term r p n = some last := by
  have old := (LampingBindingContract.unresolved_iff closed pre).mpr (fun _ => CreatedCutSocketExample.still_open pre named)
  obtain ⟨pins,missing⟩ := CreatedCutSocketExample.missing_evidence pre named
  have base := RefState.initialNet_of_steps pre
  apply LampingLinearContract.fills old
  refine ⟨_,named,base ▸ certificate last,fun xs h => (missing ⟨xs,h⟩).elim,?_⟩
  rintro _ ⟨_,hit,_⟩
  rw [pins] at hit
  contradiction

private def lookup (g : Net Tag) (pair : ProducerBindingTransport.Key) : Option Bool :=
  ((LampingCommonCut.ports g pair).bind fun pins =>
    (LampingResidualSockets.observe term pins [[.fn]]).bind BindingChoice.select) <|>
    (first g pair).bind BindingChoice.select

set_option maxRecDepth 100000 in
private theorem endpoint : ∃ z, ReferenceDriver.finish? compareRequests 60 seed = some z ∧
    LampingContactAudit.checkTraceWith lookup z.past.reverse = true ∧ z.past.reverse.length = 40 ∧
    AmbientResultCertificate.verify z 32 ([Branch.fn] :: ReferenceCertificateExamples.openMoves) =
      some OpenTerminalChoice.intended := by
  let result := ReferenceDriver.finish? compareRequests 60 seed
  have ok : result.any (fun z => LampingContactAudit.checkTraceWith lookup z.past.reverse &&
      (z.past.reverse.length == 40 && AmbientResultCertificate.verify z 32 ([Branch.fn] :: ReferenceCertificateExamples.openMoves)
        == some OpenTerminalChoice.intended)) = true := by decide +kernel
  cases h : result with
  | none => simp [h] at ok
  | some z => exact ⟨z,h,by simpa only [h,Option.any_some,Bool.and_eq_true,beq_iff_eq] using ok⟩

private theorem comparison (pre : Steps (RefStep compareRequests) k seed r) (live : HistoryOracle.LiveFan r p n) :
    ∃ pair, key r p n = some pair ∧ lookup seed.net pair = some (compareRequests r p n) := by
  obtain ⟨z,found,checked,_⟩ := endpoint
  simpa only [RefState.initialNet_of_steps pre] using
    LampingContactAudit.all_live closed (LocalTerminalDriver.frames found) (ReferenceDriver.sound found).2 checked pre live

/-- Every comparison schedule is covered. The reference classifies the
    contact before we compare its answer with the baseline oracle. -/
theorem all_contacts (pre : Steps (RefStep compareRequests) k seed r) (live : HistoryOracle.LiveFan r p n) :
    verdict term r p n = some (compareRequests r p n) := by
  obtain ⟨pair,named,bit⟩ := comparison pre live
  rcases CreatedCutSocketExample.all_contacts pre live with ⟨c,id,old⟩ | ⟨last,id,_⟩
  · cases Option.some.inj (id.symm.trans named)
    have hit : lookup seed.net (name c) = some true := by cases c <;> decide +kernel
    exact (LampingLinearContract.keeps old).trans (hit.symm.trans bit)
  · cases Option.some.inj (id.symm.trans named)
    have hit : lookup seed.net (otherName last) = some last := by cases last <;> decide +kernel
    exact (determined pre id).trans (hit.symm.trans bit)

theorem traces (ans : Answers (meaning rem) o) :
    Trace (RefFire o) fs seed r ↔ Trace (RefFire compareRequests) fs seed r := by
  classical
  let canonical : Oracle := fun s p n => decide (meaning rem s p n)
  have first : Trace (RefFire canonical) fs seed r ↔ Trace (RefFire o) fs seed r := by
    apply LampingPrefixMeaning.traces_at_input _ .nil
    intro k s p n pre live
    simp [canonical,← ans closed pre live]
  apply first.symm.trans
  apply LampingPrefixMeaning.traces_at_input _ .nil
  intro k s p n pre live
  have law := LampingLinearContract.interprets (rem := rem) (p := p) (n := n) closed pre
  rw [all_contacts pre live] at law
  simp [canonical,law,LampingLinearContract.accepts]

/-- Every maximal schedule has the same reference interaction count and the
    same root readback, including runs of any oracle answering the contract. -/
theorem maximal_read (ans : Answers (meaning rem) o) :
    (∃ r, MaximalRun (RefStep o) seed (some (40,r))) ∧
    ∀ {out}, MaximalRun (RefStep o) seed out →
      ∃ r, out = some (40,r) ∧ AmbientCopySpec.reference.denotes r OpenTerminalChoice.intended ∧
        ∀ v, AmbientCopySpec.reference.denotes r v ↔ term.NormalFormOf v := by
  obtain ⟨z,found,_,length,checked⟩ := endpoint
  have full := LocalTerminalDriver.frames found
  have path : Steps (RefStep compareRequests) 40 seed z := by rw [← length]; exact full.steps
  obtain ⟨stop,read,nf⟩ := (AmbientResultCertificate.exists_verify_iff closed path).mp ⟨_,_,checked⟩
  have ends := (ref_terminal_iff o z).mpr ((ref_terminal_iff compareRequests z).mp stop)
  have can : Steps (RefStep o) 40 seed z := by rw [← length]; exact ((traces ans).mpr full).steps
  refine ⟨⟨z,.finite can ends⟩,?_⟩
  intro out run
  obtain ⟨r,halt,agree⟩ := LampingContactAudit.maximal_of_traces
    (FrontCopyObserverSpec.refinement AmbientCopySpec.agreement) (fun e => FrontCopyMachine.commit_visible e)
    closed (fun tr => (traces ans).mp tr) path stop run
  exact ⟨r,halt,(agree _).mpr read,fun v => (agree v).trans
    ⟨fun h => (AmbientCopySpec.reference.unique read h) ▸ nf,fun h => nf.unique h ▸ read⟩⟩

end S8S10.PortOrigin.CreatedCutLinearBindings
