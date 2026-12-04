import S8S10.BinaryCopyExamples
import S8S10.LambdaSocketGeometry
import S8S10.OpenHistoryWire

namespace S8S10.PortOrigin.SocketRowExposures

open Source (Addr)
open Development (Mark Marked)
open LambdaSocketRows (Sockets locate now Answer)
open FiniteSourceHistory (check initial run)
open BinaryCopyExamples
open SocketRowHistory (fromKey At reports)
open ProducerBindingTransport (key)
open SourceReportSchedules (reader)
open SourceTableSemantics (Justifies)

/-- A row found by the earlier recognizer gives a structural window of the
    new recognizer at the very same source state. -/
private def extendsOld (s : Marked) :=
  [false,true].all fun i => !(OpenLocalHistory.shellWindow s i).isSome ||
    (locate Source.openSource s openTickets i).isSome

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem extends_cert : check extendsOld 12 (initial Source.openSource) = true := by decide +kernel

theorem open_exposed (seen : OpenLocalHistory.Exposes xs) : Exposed Source.openSource openTickets xs := by
  obtain ⟨end_,go,_⟩ := seen.legal
  refine ⟨⟨end_,go⟩,fun i => ?_⟩
  obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp (seen i)
  obtain ⟨pre,rest,s,split_,ran,shell⟩ := OpenHistoryWire.window_prefix hit
  have valid := FiniteSourceHistory.check_sound extends_cert (FiniteSourceHistory.reach_of_run ran)
  have pass := List.all_eq_true.mp valid i (by cases i <;> simp)
  simp only [shell,Option.isSome_some,Bool.not_true,Bool.false_or] at pass
  obtain ⟨r,found⟩ := Option.isSome_iff_exists.mp pass
  exact ⟨pre,rest,s,r,split_,ran,found⟩

theorem staggered : (∃ rows, reports At Source.openSource Trace.openStart.net openKey OpenLocalHistory.staggered rows) ∧
    ∀ n : Fin (OpenLocalHistory.staggered.length + 1),
    ((run (initial Source.openSource) (OpenLocalHistory.staggered.take n.val)).map fun s =>
      (locate Source.openSource s openTickets false).isSome && (locate Source.openSource s openTickets true).isSome) = some false := by
  exact ⟨(exists_iff open_cert open_native).mpr (open_exposed OpenLocalHistory.orders_expose.2.2),by decide +kernel⟩

def sharedFirst : List Addr := [RepeatedSource.sharedInnerCut,[]]
def copiedFirst : List Addr := [[],RepeatedLocalHistory.underLambda false,RepeatedLocalHistory.underLambda true]

def lastRow (t : Term) (tickets : Sockets) (xs : List Addr) (i : Bool) : Option Answer := do
  let s ← run (initial t) xs
  let row ← locate t s tickets i
  now row s

def trail (ans : Answer) (j : Bool) : Option (List Addr) := ((ans.get j).head?).map (fun h => h.varMark.copies)

theorem at_end (hit : lastRow t tickets xs i = some a) : At t tickets xs i a := by
  obtain ⟨s,ran,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨row,found,seen⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨xs,[],s,row,by simp,ran,found,seen⟩

theorem end_exposed (seen : ∀ i, (lastRow t tickets xs i).isSome = true) : Exposed t tickets xs := by
  have one (i : Bool) := at_end (Option.isSome_iff_exists.mp (seen i)).choose_spec
  obtain ⟨s,ran,_⟩ := Option.bind_eq_some_iff.mp (Option.isSome_iff_exists.mp (seen false)).choose_spec
  refine ⟨⟨s,ran⟩,fun i => ?_⟩
  obtain ⟨pre,rest,u,row,split_,go,ok,_⟩ := one i
  exact ⟨pre,rest,u,row,split_,go,ok⟩

def order (early : Bool) := if early then sharedFirst else copiedFirst

theorem repeated_reports (early c : Bool) : ∃ rows,
    reports At RepeatedSource.source RepeatedTrace.initial.net (repKey c) (order early) rows := by
  apply (exists_iff (repeated_cert c) (repeated_native c)).mpr
  apply end_exposed
  intro i; cases early <;> cases c <;> cases i <;> decide +kernel

theorem actual_words (c i : Bool) :
    ((lastRow RepeatedSource.source (repTickets c) sharedFirst i).bind (trail · i)) =
      some [RepeatedSource.siteF c,RepeatedSource.siteX i] ∧
    ((lastRow RepeatedSource.source (repTickets c) copiedFirst i).bind (trail · i)) =
      some [RepeatedSource.siteF c,RepeatedSource.siteX i,RepeatedSource.siteF c] := by
  cases c <;> cases i <;> decide +kernel

private theorem choice {R : SourceReportSchedules.Reports}
    (base : r.initialNet = g) (atSite : key r p n = some k)
    (exists_ : ∃ xs rows, R t g k xs rows) (unique : ∀ {xs rows}, R t g k xs rows → BindingChoice.select rows = some d) :
    Justifies (reader R) t r p n bit ↔ bit = d := by
  constructor
  · rintro ⟨xs,rows,⟨id,named,seen⟩,sel⟩
    cases Option.some.inj (named.symm.trans atSite)
    rw [base] at seen
    exact Option.some.inj (sel.symm.trans (unique seen))
  · rintro rfl
    obtain ⟨xs,rows,seen⟩ := exists_
    exact ⟨xs,rows,⟨_,atSite,base.symm ▸ seen⟩,unique seen⟩

/-- Every actual first contact on this input has its source decision, without
    taking an oracle decision or any source report as a premise. -/
theorem open_first (pre : Schedule.Steps (RefStep o) nSteps Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) :
    Justifies (reader (reports At)) Source.openSource r p n d ↔ d = false := by
  obtain ⟨_,base,_,⟨k,hk,canonical⟩,_,_⟩ := OpenSourceTable.first_read pre first live OpenLocalHistory.orders_expose.1
  have hk' : key r p n = some openKey := hk.trans (canonical.symm.trans (Option.some_get _).symm)
  exact choice (R := reports At) (t := Source.openSource) (d := false) base hk' ⟨_,staggered.1⟩ open_select

theorem repeated_site (c : Bool) (pre : Schedule.Steps (RefStep o) nSteps RepeatedTrace.initial r)
    (named : RepeatedAllScheduleContacts.classify r p n = some (if c then 4 else 5)) :
    Justifies (reader (reports At)) RepeatedSource.source r p n d ↔ d = true :=
  choice (R := reports At) (t := RepeatedSource.source) (d := true) (k := repKey c)
    (RefState.initialNet_of_steps pre) (RepeatedAllScheduleContacts.classify_iff (i := if c then 4 else 5) |>.mp named)
    ⟨_,repeated_reports true c⟩ (repeated_select c)

end S8S10.PortOrigin.SocketRowExposures
