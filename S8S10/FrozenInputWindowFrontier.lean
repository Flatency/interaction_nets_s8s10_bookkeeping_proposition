import S8S10.WindowedChurchSchedules
import S8S10.FrozenChurchDynamicBinding

namespace S8S10.PortOrigin.FrozenInputWindowFrontier

open TwoCommReadbackExample (source closed)
open InputGraphCopyWindows (allReports)
open SourceReportSchedules (Reports Selects reader)
open LampingFrozenAdmission (seed sites)
open ProducerBindingTransport (Key key)
open SourceHistoryJoin (Contact)
open Schedule (Trace Steps Unlabelled)
open SourceTableSemantics (Justifies Fires)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def missing (t : Term) (g : Net Tag) (k : Key) :=
  (GroupedLambdaSockets.fromKey g k).isNone && (CopiedFanReports.site g k).isNone &&
  !InputGraphSpineBindings.accepted g t k && (InputGraphSocketBindings.exposure t g k).isNone

theorem missing_no_table (ct : t.Closed) (h : missing t g k = true) :
    ¬ SharedInputGraphSpec.computed t g k xs w := by
  obtain ⟨⟨⟨front,child⟩,off⟩,cut⟩ := (by simpa only [missing,Bool.and_eq_true_iff] using h :
    (((GroupedLambdaSockets.fromKey g k).isNone = true ∧ (CopiedFanReports.site g k).isNone = true) ∧
      (!InputGraphSpineBindings.accepted g t k) = true) ∧ (InputGraphSocketBindings.exposure t g k).isNone = true)
  rintro (old | spine | socket)
  · rcases (InputGraphMeetingSpec.reports_iff ct).mp old with ⟨_,_,_,found,_⟩ | ⟨_,_,_,found,_⟩
    · rw [Option.isNone_iff_eq_none.mp front] at found; contradiction
    · rw [Option.isNone_iff_eq_none.mp child] at found; contradiction
  · exact Bool.noConfusion ((Bool.not_eq_true' .. |>.mp off).symm.trans ((InputGraphSpineBindings.reports_iff ct).mp spine).1)
  · obtain ⟨e,found,_⟩ := (InputGraphSocketBindings.reports_iff ct).mp socket
    rw [Option.isNone_iff_eq_none.mp cut] at found; contradiction

private theorem count : sites.length = 10 := by decide +kernel
def atSite (i : Fin 10) := sites[i.val]'(by rw [count]; exact i.isLt)
def name (c : Contact) := key c.state c.positive c.negative
private theorem named_all : ∀ i : Fin 10, (name (atSite i)).isSome = true := by decide +kernel
def producer (i : Fin 10) := (name (atSite i)).get (named_all i)
theorem named (i : Fin 10) : name (atSite i) = some (producer i) := (Option.some_get _).symm

abbrev g := compileRoot allLAPP source
abbrev checked := Fires (reader allReports) source
def script : List Source.Addr := [[],[.body]]

private def earlier (c : Contact) := (name c).any fun k =>
  let net := c.state.initialNet
  (InputGraphSpineBindings.accepted net source k && !c.answer) ||
  ((InputGraphSocketBindings.exposure source net k).bind (fun e => BindingChoice.select (e.ports.rows source e.next)) == some c.answer)

private def extra (c : Contact) := (name c).any fun k =>
  (FrozenSocketOrigins.pins source c.state.initialNet k).any fun p =>
    SourceSocketPins.check source p [[]] [.body] && BindingChoice.select p.cells == some c.answer

private theorem earlier_ok (h : earlier c = true) :
    Justifies (reader SharedInputGraphSpec.computed) source c.state c.positive c.negative c.answer := by
  obtain ⟨id,atKey,yes⟩ := (Option.any_eq_true ..).mp h
  apply (SharedInputGraphSpec.named _ atKey).mpr
  apply (SharedInputGraphSpec.selects_add ..).mpr
  right
  apply (SharedInputGraphSpec.selects_add ..).mpr
  rcases Bool.or_eq_true_iff.mp yes with left | right
  · obtain ⟨sp,bit⟩ := Bool.and_eq_true_iff.mp left
    exact .inl ((InputGraphSpineBindings.selects_iff closed).mpr ⟨sp,by simpa using bit⟩)
  · exact .inr ((InputGraphSocketBindings.selects_iff closed).mpr (beq_iff_eq.mp right))

private theorem extra_ok (h : extra c = true) : Justifies (reader allReports) source c.state c.positive c.negative c.answer := by
  obtain ⟨id,atKey,yes⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨p,pins,test⟩ := (Option.any_eq_true ..).mp yes
  obtain ⟨win,bit⟩ := Bool.and_eq_true_iff.mp test
  have reported := (InputGraphCopyWindows.reports_iff closed).mpr
    ⟨p,pins,SourceSocketPins.witnessed (pre := [[]]) (cut := [.body]) win⟩
  exact ⟨_,_,⟨_,atKey,Or.inr reported⟩,beq_iff_eq.mp bit⟩

private theorem anyTrace (tr : Trace (SourceAllowedRuns.Allowed law) fs s u) :
    Trace LampingReferenceTraces.AnyFire fs s u := by
  induction tr with | nil => exact .nil | cons one _ ih => exact .cons one.1 ih

private theorem before (i : Fin 10) :
    ∃ o, Trace (RefFire o) (atSite i).state.past.reverse seed (atSite i).state := by
  obtain ⟨o,path⟩ := FiniteReferenceSites.realize (anyTrace LampingFrozenAdmission.allowed_run)
  obtain ⟨_,init⟩ := TraceSourceJoin.reached .nil path (atSite i) (List.getElem_mem ..)
  obtain ⟨fs,tr,_⟩ := init.labels
  refine ⟨o,?_⟩
  rw [FixedReference.past_of_trace tr]
  simpa only [seed,refInit,List.append_nil,List.reverse_reverse] using tr

/-- The first six choices have affirmative reports on the unextended
    reader. Thus the new contact is reached without using the missing bit. -/
theorem prefix34 : Trace (Fires (reader SharedInputGraphSpec.computed) source)
    (atSite 6).state.past.reverse seed (atSite 6).state := by
  obtain ⟨_,tr⟩ := before 6
  apply SourceTableSemantics.realize tr
  have tests : (TraceSourceJoin.contacts [] (atSite 6).state.past.reverse).all earlier := by decide +kernel
  exact fun c mem => earlier_ok (List.all_eq_true.mp tests c mem)

private theorem sizes : (atSite 6).state.past.length = 34 ∧ (atSite 7).state.past.length = 35 ∧
    missing source g (producer 6) = true ∧ missing source g (producer 7) = true ∧
    (atSite 6).state.initialNet = g ∧ (atSite 7).state.initialNet = g := by decide +kernel

theorem no_old (xs w) : ¬ reader SharedInputGraphSpec.computed source (atSite 6).state (atSite 6).positive (atSite 6).negative xs w := by
  rintro ⟨id,hit,obs⟩
  cases Option.some.inj (hit.symm.trans (named 6))
  exact missing_no_table closed sizes.2.2.1 (sizes.2.2.2.2.1 ▸ obs)

def pins := (FrozenSocketOrigins.pins source g (producer 6)).get (by decide +kernel)
private theorem pins_found : FrozenSocketOrigins.pins source g (producer 6) = some pins := (Option.some_get _).symm

theorem at34 :
    (atSite 6).state.past.length = 34 ∧ HistoryOracle.LiveFan (atSite 6).state (atSite 6).positive (atSite 6).negative ∧
    reader allReports source (atSite 6).state (atSite 6).positive (atSite 6).negative script pins.cells ∧
    (∀ xs w, reader allReports source (atSite 6).state (atSite 6).positive (atSite 6).negative xs w →
      w = pins.cells ∧ 2 ≤ xs.length) ∧
    ∀ b, Justifies (reader allReports) source (atSite 6).state (atSite 6).positive (atSite 6).negative b ↔ b = true := by
  have test : SourceSocketPins.check source pins [[]] [.body] = true := by decide +kernel
  have born : pins.funBinder.copies ≠ [] := by decide +kernel
  have sel : BindingChoice.select pins.cells = some true := by decide +kernel
  have obs : InputGraphCopyWindows.computed FrozenSocketOrigins.pins source g (producer 6) script pins.cells :=
    (InputGraphCopyWindows.reports_iff closed).mpr ⟨_,pins_found,SourceSocketPins.witnessed (pre := [[]]) (cut := [.body]) test⟩
  have report : reader allReports source (atSite 6).state (atSite 6).positive (atSite 6).negative script pins.cells :=
    ⟨_,named 6,sizes.2.2.2.2.1.symm ▸ Or.inr obs⟩
  have law {xs w} (rd : reader allReports source (atSite 6).state (atSite 6).positive (atSite 6).negative xs w) : w = pins.cells ∧ 2 ≤ xs.length := by
    obtain ⟨id,hit,h | h⟩ := rd
    · exact (no_old xs w ⟨_,hit,h⟩).elim
    · cases Option.some.inj (hit.symm.trans (named 6))
      rw [sizes.2.2.2.2.1] at h
      exact ⟨InputGraphCopyWindows.value closed pins_found h,InputGraphCopyWindows.copied_min pins_found born closed h⟩
  refine ⟨sizes.1,?_,report,fun _ _ => law,fun b => ?_⟩
  · exact (First.mem_moves (atSite 6).state.net ⟨(atSite 6).positive,(atSite 6).negative,.dupPos,.dupNeg⟩).mp (by decide +kernel)
  · exact ⟨fun ⟨_,_,rd,pick⟩ => Option.some.inj (pick.symm.trans ((law rd).1 ▸ sel)),
      fun eq => ⟨_,_,report,eq ▸ sel⟩⟩

theorem prefix35 : Trace checked (atSite 7).state.past.reverse seed (atSite 7).state := by
  obtain ⟨_,tr⟩ := before 7
  apply SourceTableSemantics.realize tr
  have tests : (TraceSourceJoin.contacts [] (atSite 7).state.past.reverse).all (fun c => earlier c || extra c) := by decide +kernel
  intro c mem
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp tests c mem) with old | new_
  · obtain ⟨xs,w,⟨id,hit,rows⟩,bit⟩ := earlier_ok old
    exact ⟨xs,w,⟨id,hit,Or.inl rows⟩,bit⟩
  · exact extra_ok new_

/-- Absence is universal in the source script. A longer search cannot
    cover this waiting pair for these decoders, even on a normalizing term. -/
theorem at35 : (atSite 7).state.past.length = 35 ∧
    HistoryOracle.LiveFan (atSite 7).state (atSite 7).positive (atSite 7).negative ∧
    ∀ xs w, ¬ reader allReports source (atSite 7).state (atSite 7).positive (atSite 7).negative xs w := by
  refine ⟨sizes.2.1,(First.mem_moves (atSite 7).state.net ⟨(atSite 7).positive,(atSite 7).negative,.dupPos,.dupNeg⟩).mp (by decide +kernel),?_⟩
  rintro xs w ⟨id,hit,rd⟩
  cases Option.some.inj (hit.symm.trans (named 7))
  rw [sizes.2.2.2.2.2] at rd
  rcases rd with old | more
  · exact missing_no_table closed sizes.2.2.2.1 old
  · obtain ⟨p,found,_⟩ := (InputGraphCopyWindows.reports_iff closed).mp more
    have none_ : FrozenSocketOrigins.pins source g (producer 7) = none :=
      Option.isNone_iff_eq_none.mp (by decide +kernel)
    rw [none_] at found; contradiction

theorem not_covered : ¬ SourceDecisionView.Covered (reader allReports) ReachableSourceReference.closedInputs := by
  intro full
  let s : SourceDecisionView.Site (reader allReports) ReachableSourceReference.closedInputs :=
    ⟨allLAPP,source,closed,_,_,_,_,prefix35,at35.2.1⟩
  obtain ⟨_,xs,w,obs,_⟩ := full s
  exact at35.2.2 xs w obs

end S8S10.PortOrigin.FrozenInputWindowFrontier
