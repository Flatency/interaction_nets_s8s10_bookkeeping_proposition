import S8S10.DynamicCopySockets
import S8S10.ReachableSourceReference

namespace S8S10.PortOrigin.DynamicCopyExtension

open ProducerBindingTransport (key)
open LampingResidualCutReader (combined)
open SourceTableSemantics (Reader Fires Justifies)
open Schedule (Trace Steps Unlabelled)
open ReachableSourceReference (Represents)

/-- Both failures can be read from the producer trees and initial wiring.
    No test of whether ANN or COMM is justified is used. -/
def Missing (r : RefState) (p n : Nat) : Prop :=
  ∃ pair, key r p n = some pair ∧ LampingPrefixSearch.requests r.initialNet pair = none ∧
    LampingCommonCut.ports r.initialNet pair = none

theorem Missing.no_old (miss : Missing r p n) : ¬ combined t r p n ps rows := by
  obtain ⟨pair,named,req,pins⟩ := miss
  rintro ((view | cut) | later)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,name,legal,win,term,_⟩ := view
    have need := LampingSourceTableReader.requests_needed named
      (LampingSourceTableReader.window_iff.mpr ⟨_,_,_,_,_,_,name,legal,win,term⟩)
    simp [req] at need
  · obtain ⟨_,_,_,_,name,atPins,_⟩ := cut
    cases Option.some.inj (name.symm.trans named)
    simp [pins] at atPins
  · obtain ⟨_,_,_,_,_,_,name,atPins,_⟩ := later
    cases Option.some.inj (name.symm.trans named)
    simp [pins] at atPins

def reader : Reader := fun t r p n ps rows =>
  combined t r p n ps rows ∨ (Missing r p n ∧ DynamicCopySockets.reader t r p n ps rows)

theorem at_missing (miss : Missing r p n) :
    reader t r p n ps rows ↔ DynamicCopySockets.reader t r p n ps rows :=
  ⟨fun h => h.elim (fun old => (miss.no_old old).elim) And.right,fun h => .inr ⟨miss,h⟩⟩

theorem at_old_report (reported : combined t r p n earlier table) :
    reader t r p n ps rows ↔ combined t r p n ps rows :=
  ⟨fun h => h.elim id (fun ⟨miss,_⟩ => (miss.no_old reported).elim),Or.inl⟩

theorem checked {t : Term} (ct : t.Closed) (h : reader t r p n ps rows) :
    LampingMarkedWireCheck.Checked t ps rows :=
  h.elim (LampingMarkedWireCheck.checked ct) (fun ⟨_,more⟩ => DynamicCopySockets.checked ct more)

theorem same_tables (l : Steps (RefStep o) k (refInit A t) r)
    (h : Steps (RefStep q) m (refInit A t) z)
    (same : ProducerBindingTransport.Same r p n z a b) : reader t r p n = reader t z a b := by
  have old := LampingResidualCutReader.same_tables l h same
  have more := DynamicCopySockets.same_tables l h same
  obtain ⟨pair,x,y⟩ := same
  funext ps rows
  simp only [reader,old,more,Missing,x,y,RefState.initialNet_of_steps l,RefState.initialNet_of_steps h]

/-- Wherever the old reader covers every reachable live pair, adding this
    interpretation preserves *all* schedules, even if some pairs have more
    than one admissible decision. Neither a total oracle nor an NF is needed. -/
theorem conservative_of {old more : Reader}
    (inc : ∀ {t r p n ps rows}, old t r p n ps rows → more t r p n ps rows)
    (keep : ∀ {t r p n a b ps rows}, old t r p n a b → more t r p n ps rows → old t r p n ps rows)
    (cover : SourceDecisionView.Covered old P) (input : P A t) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires more t) (Fires old t) := by
  intro k r before f s
  obtain ⟨fs,trace,_⟩ := before.labels
  constructor
  · rintro ⟨raw,why⟩
    refine ⟨raw,?_⟩
    intro d label
    obtain ⟨_,edge⟩ := raw
    let site : SourceDecisionView.Site old P :=
      ⟨A,t,input,fs,r,f.positiveId,f.negativeId,trace,SourcePrefixReplay.fan_active edge label⟩
    obtain ⟨_,ps,rows,report,_⟩ := cover site
    obtain ⟨moves,out,h,pick⟩ := why d label
    exact ⟨moves,out,keep report h,pick⟩
  · rintro ⟨raw,why⟩
    refine ⟨raw,?_⟩
    intro d label
    obtain ⟨ps,rows,h,pick⟩ := why d label
    exact ⟨ps,rows,inc h,pick⟩

theorem conservative (cover : SourceDecisionView.Covered combined P) (input : P A t) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires reader t) (Fires combined t) :=
  conservative_of (old := combined) (more := reader) (fun old => Or.inl old) (fun old => (at_old_report old).mp) cover input

theorem keeps_oracle (rep : Represents combined P o) : Represents reader P o := by
  have cover : SourceDecisionView.Covered combined P := fun s =>
    ⟨_,(ReachableSourceReference.represents_iff.mp rep s _).mpr rfl⟩
  intro A t input fs r
  exact (rep input fs r).trans (SourceAllowedRuns.AgreesFrom.traces (conservative cover input) .nil).symm

theorem initial_on_trace (path : Schedule.Trace (Fires R t) fs r z) : z.initialNet = r.initialNet := by
  induction path with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨_,edge⟩ := head.1
    exact ih.trans edge.initialNet_eq

/-- A finite strict schedule may use evidence from different source histories
    at consecutive steps. Delaying a live pair preserves its producers even
    for such schedules, without first choosing a total oracle. -/
theorem waiting (path : Trace (Fires R t) fs r z)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (p,n))
    (wf : r.net.WellFormed nativeSignature boundary) (live : HistoryOracle.LiveFan r p n) :
    HistoryOracle.LiveFan z p n ∧ key z p n = key r p n := by
  induction path with
  | nil => exact ⟨live,rfl⟩
  | @cons r f u tail z first rest ih =>
    obtain ⟨_,edge⟩ := first.1
    have one : Trace _ [f] r u := .cons edge .nil
    have apartOne : ∀ e ∈ [f], (e.positiveId,e.negativeId) ≠ (p,n) := by
      intro e mem; exact (List.mem_singleton.mp mem) ▸ skip f (.head _)
    obtain ⟨active,_,apart,_⟩ := PropagatedSocket.delay one apartOne wf live
    have pos := SocketCausality.retained one live.2.1 (fun e mem => ⟨(apart e mem).1,(apart e mem).2.1⟩)
    have neg := SocketCausality.retained one live.2.2.1 (fun e mem => ⟨(apart e mem).2.2.1,(apart e mem).2.2.2⟩)
    obtain ⟨last,eq⟩ := ih (fun e mem => skip e (.tail f mem)) (edge.wellFormed wf) active
    exact ⟨last,eq.trans (by simp only [key,pos,neg])⟩

end S8S10.PortOrigin.DynamicCopyExtension
