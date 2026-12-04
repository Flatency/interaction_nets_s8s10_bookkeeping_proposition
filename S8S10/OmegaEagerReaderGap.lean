import S8S10.OmegaGenerationReport
import S8S10.DynamicCopyExtension
import S8S10.LampingReportAudit
import S8S10.ReachableSourceReference
import S8S10.SpreadCopyOmega

namespace S8S10.PortOrigin.OmegaEagerReaderGap

open Lamping
open ReferenceExamples (omega)
open ProducerBindingTransport (key)
open SourceTableSemantics (Fires Justifies)
open LampingResidualCutReader (combined)
open FrontCopyFanHistory (compareRequests)
open Schedule (Trace Steps)
open OmegaGenerationReport (paths)
open OmegaLampingProducerPorts (state history)
open LampingSourceTableReader (markings)
open ReachableSourceReference (Admitted Represents closedInputs)

/-- If neither decoder accepts the native producers, source development alone
    cannot generate a report. This holds even for empty or unselectable rows. -/
theorem no_report (named : key r p n = some pair)
    (req : LampingPrefixSearch.requests r.initialNet pair = none)
    (pins : LampingCommonCut.ports r.initialNet pair = none) :
    ¬ combined t r p n ps rows := by
  exact DynamicCopyExtension.Missing.no_old ⟨pair,named,req,pins⟩

def eager : Placement := fun _ => true
abbrev seed := refInit eager omega
def endpoint := Nat.repeat (ReferenceDriver.tick compareRequests) 11 seed
abbrev frames := endpoint.past.reverse

private theorem closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
private abbrev scripts := [paths 0, paths 1]

private theorem scripts_legal : ∀ ps ∈ scripts, LampingContactAudit.Legal omega ps := by
  have leg (k : Nat) : LampingContactAudit.Legal omega (paths k) :=
    ⟨_,history k,OmegaLampingProducerPorts.complete k,OmegaGenerationReport.history_paths k⟩
  simp only [scripts,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl) <;> apply leg

theorem native : Trace (RefFire compareRequests) frames seed endpoint := by
  obtain ⟨k,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 11 seed
  change Steps (RefStep compareRequests) k seed endpoint at pre
  obtain ⟨fs,tr,_⟩ := pre.labels
  have hist : endpoint.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace tr
  simpa only [frames,hist,List.reverse_reverse] using tr

set_option maxRecDepth 65536 in
theorem strict_prefix : frames.length = 11 ∧
    (TraceSourceJoin.contacts [] frames).map (·.answer) = [false,true,true,false] ∧
    Trace (Fires combined omega) frames seed endpoint := by
  exact ⟨by decide +kernel,by decide +kernel,LampingReportAudit.accepts_trace closed scripts_legal native
    (by decide +kernel)⟩

private def missing (p n : Nat) : Bool :=
  (key endpoint p n).any fun pair =>
    (LampingPrefixSearch.requests endpoint.initialNet pair).isNone &&
    (LampingCommonCut.ports endpoint.initialNet pair).isNone

private theorem of_missing (hit : missing p n = true) : ∀ ps rows, ¬ combined omega endpoint p n ps rows := by
  cases name : key endpoint p n with
  | none => simp [missing,name] at hit
  | some pair =>
    simp only [missing,name,Option.any_some,Bool.and_eq_true_iff,Option.isNone_iff_eq_none] at hit
    exact fun _ _ => no_report name hit.1 hit.2

theorem gap : HistoryOracle.LiveFan endpoint 29 21 ∧
    ∀ ps rows, ¬ combined omega endpoint 29 21 ps rows :=
  ⟨by decide +kernel,of_missing (by decide +kernel)⟩

theorem second_gap : HistoryOracle.LiveFan endpoint 25 28 ∧
    ∀ ps rows, ¬ combined omega endpoint 25 28 ps rows :=
  ⟨by decide +kernel,of_missing (by decide +kernel)⟩

private def produced : SocketCausality.Tree → Option (Action × Nat)
  | .input _ => none
  | .output action slot _ _ => some (action,slot)

/-- The outermost producers explain which physical sockets are missing.
    The slot numbers refer to the native RHS. They are independent of the
    fresh names of its agents. -/
theorem producers :
    ((key endpoint 29 21).map (fun (x,y) => (produced x,produced y)) =
      some (some (actionOf .dupPos .app false,3),some (actionOf .lam .dupNeg false,3))) ∧
    ((key endpoint 25 28).map (fun (x,y) => (produced x,produced y)) =
      some (some (actionOf .dupPos .dupNeg false,3),some (actionOf .dupPos .app false,2))) := by
  decide +kernel

private def staticOK (r : RefState) (p n : Nat) (bit : Bool) :=
  (key r p n).any fun pair => (LampingPrefixSearch.requests r.initialNet pair).isNone &&
    (LampingCommonCut.query omega r.initialNet pair).all (· == bit) &&
    (LampingCommonCut.ports r.initialNet pair).all (fun pins =>
      (LampingResidualSockets.window (FiniteSourceHistory.initial omega) pins).all fun w =>
        (BindingChoice.select (markings (state 1) (w.rows omega))).all (· == bit))

private theorem static_sound (ok : staticOK r p n bit = true)
    (why : Justifies combined omega r p n b) : b = bit := by
  cases name : key r p n with
  | none => simp [staticOK,name] at ok
  | some pair =>
    simp only [staticOK,name,Option.any_some,Bool.and_eq_true_iff,Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨req,cut⟩,last⟩ := ok
    obtain ⟨ps,rows,((producer | common) | later),sel⟩ := why
    · obtain ⟨_,_,view,_⟩ := (LampingSourceTableReader.justifies_iff closed).mp ⟨ps,rows,producer,sel⟩
      have hit := LampingSourceTableReader.requests_needed name view
      simp [req] at hit
    · have hit := (LampingCommonCut.justifies_iff name).mp ⟨ps,rows,common,sel⟩
      simpa [hit] using cut
    · obtain ⟨pins,w,win,⟨other,id_,atPins⟩,_,rfl⟩ := OmegaGenerationReport.residual_at_start later
      cases Option.some.inj (id_.symm.trans name)
      simpa [atPins,win,sel] using last

private def forced (c : SourceHistoryJoin.Contact) : Bool :=
  ((OmegaDynamicCoverage.locate c.state c.positive c.negative).isSome && !c.answer) ||
    staticOK c.state c.positive c.negative c.answer

private theorem choices (c : SourceHistoryJoin.Contact) (mem : c ∈ TraceSourceJoin.contacts [] frames) :
    ∀ b, Justifies combined omega c.state c.positive c.negative b → b = c.answer := by
  have checked : (TraceSourceJoin.contacts [] frames).all forced = true := by decide +kernel
  obtain left | right := Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked c mem)
  · obtain ⟨someGen,bit⟩ := Bool.and_eq_true_iff.mp left
    obtain ⟨k,hit⟩ := Option.isSome_iff_exists.mp someGen
    obtain ⟨_,pre⟩ := TraceSourceJoin.reached (.nil (s := seed)) native c mem
    exact fun _ why => ((OmegaGenerationReport.crossing_choice pre hit).mp why).trans ((Bool.not_eq_true' _).mp bit).symm
  · exact fun _ why => static_sound right why

/-- A total selector must reproduce any particular native prefix whose earlier
    fan decisions are forced. The uniqueness test is only along this prefix. -/
theorem replay_forced {R : SourceTableSemantics.Reader} {P : SourceDecisionView.Inputs}
    {o q : Oracle} {A t} (within : Admitted R P o) (input : P A t)
    (path : Trace (RefFire q) fs r s)
    (pre : Steps (RefStep o) k (refInit A t) r)
    (unique : ∀ c ∈ TraceSourceJoin.contacts r.past fs, ∀ b, Justifies R t c.state c.positive c.negative b → b = c.answer) :
    Trace (RefFire o) fs r s := by
  induction path generalizing k with
  | nil => exact .nil
  | @cons r f v fs s edge tail ih =>
    have before : f.before = r.net := by cases edge; rfl
    have after_ : v.past = f :: r.past := by cases edge; rfl
    have e : RefFire o r f v := by
      apply SourcePrefixReplay.switch_step edge
      intro b paired
      let c : SourceHistoryJoin.Contact := ⟨r,f.positiveId,f.negativeId,b⟩
      have first : c ∈ TraceSourceJoin.contacts r.past (f :: fs) := by
        simp [c,TraceSourceJoin.contacts,paired,before]
      exact unique c first _ (ReachableSourceReference.admitted_iff.mp within input pre
        (SourcePrefixReplay.fan_active edge paired))
    refine .cons e (ih (pre.snoc ⟨_,e⟩) ?_)
    intro c mem
    exact unique c (List.mem_append_right _ (after_ ▸ mem))

/-- Even when an oracle only has to select one justified patch, it cannot
    avoid this site by making a different justified choice earlier. -/
theorem no_selector {P : SourceDecisionView.Inputs} (incl : P eager omega) :
    ¬ ∃ o, Admitted combined P o := by
  rintro ⟨o,within⟩
  have path := replay_forced within incl native .nil choices
  obtain ⟨ps,rows,read,_⟩ := ReachableSourceReference.admitted_iff.mp within incl path.steps gap.1
  exact gap.2 ps rows read

theorem not_covered {P : SourceDecisionView.Inputs} (incl : P eager omega) :
    ¬ SourceDecisionView.Covered combined P := by
  intro cover
  let site : SourceDecisionView.Site combined P := ⟨eager,omega,incl,frames,endpoint,29,21,strict_prefix.2.2,gap.1⟩
  obtain ⟨_,ps,rows,read,_⟩ := cover site
  exact gap.2 ps rows read

theorem no_closed_reference : ¬ ∃ o, Represents combined closedInputs o := by
  rintro ⟨o,rep⟩
  exact no_selector (P := closedInputs) closed ⟨o,fun inp path => (rep inp _ _).mp path⟩

/-- The three readers already have a graph-backed proof for every report.
    That proof obligation alone does not imply coverage of live native pairs. -/
theorem checked_without_coverage :
    (∀ {t : Term} {r p n ps rows}, t.Closed → combined t r p n ps rows →
      LampingMarkedWireCheck.Checked t ps rows) ∧
      ¬ SourceDecisionView.Covered combined closedInputs :=
  ⟨LampingMarkedWireCheck.checked,not_covered closed⟩

/-- Any covering extension that retains the old reports must explain *both*
    sites using genuinely new reports. No particular answer is prescribed. -/
theorem necessary_for_extension {extra : SourceTableSemantics.Reader} {P : SourceDecisionView.Inputs}
    (incl : P eager omega) (cover : SourceDecisionView.Covered (SourceTableSemantics.union combined extra) P) :
    (∃ b, Justifies extra omega endpoint 29 21 b) ∧ ∃ b, Justifies extra omega endpoint 25 28 b := by
  have reached := SourceTableSemantics.mono_trace (Q := SourceTableSemantics.union combined extra)
    (fun old => Or.inl old) strict_prefix.2.2
  have explain {p n} (live : HistoryOracle.LiveFan endpoint p n)
      (miss : ∀ ps rows, ¬ combined omega endpoint p n ps rows) : ∃ b, Justifies extra omega endpoint p n b := by
    let s : SourceDecisionView.Site (SourceTableSemantics.union combined extra) P :=
      ⟨eager,omega,incl,frames,endpoint,p,n,reached,live⟩
    obtain ⟨b,ps,rows,(old | more),sel⟩ := cover s
    · exact (miss _ _ old).elim
    · exact ⟨b,ps,rows,more,sel⟩
  exact ⟨explain gap.1 gap.2,explain second_gap.1 second_gap.2⟩

end S8S10.PortOrigin.OmegaEagerReaderGap
