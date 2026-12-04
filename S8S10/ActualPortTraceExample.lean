import S8S10.ActualPortReports
import S8S10.LampingExactFamilyReplay
import S8S10.SingletonFamilyScript
import S8S10.PortHistoryTraceExample

namespace S8S10.PortOrigin.ActualPortTraceExample

open Lamping
open PortHistoryExposure
open PortHistory (Plan History sourceRead)
open PortHistoryGraphWindows (Visits Reading)
open LampingPortContinuation (Point)
open TraceSourceJoin (contacts)
open GeneralPortSnapshots (atState)
open ProducerBindingTransport (key)
open SourceReportSchedules (Selects reader)
open PositiveReportSupport (confirmed)
open SourceTableSemantics (Fires Justifies)
open Schedule (Trace MaximalRun Unlabelled)

abbrev raw := ActualPortReports.raw PortHistoryDecoder.decode
abbrev meaning := confirmed raw

theorem complete_family : RepresentativePortReplay.FamilyScript program script :=
  SingletonFamilyScript.sound (by decide +kernel)

private theorem same_table (q : Plan) :
    ((Admitted.sameCheckpoint q).read (sourceRead program)) = atState program snapshot q := by
  induction q with
  | start => rfl
  | cross q b w ih => simp only [Admitted.sameCheckpoint,History.read,atState,sourceRead,ih]

/-- Follow one fixed Flatency trace before the first window and read every
    later window at that same endpoint. -/
def visits {G : LampingReferenceFactor.GraphFor program}
    (pre : AG.GraphTrace (LampingReferenceFactor.initial program) G ss) : (q : Plan) → Visits program q G
  | .start w => .first w pre
  | .cross q b w => .next (visits pre q) b w (.refl G)

private theorem visit_read (p : Point program G ss a x snapshot) (q : Plan) :
    ∃ ps, ∃ h : History program q ps snapshot,
      Reading (visits p.projected.graph_trace q) a x h (atState program snapshot q) := by
  induction q with
  | start w =>
    exact ⟨_,_,w.same (fun _ _ => p.binds closed) ▸ Reading.first w p.projected.graph_trace p⟩
  | cross q b w ih =>
    obtain ⟨ps,h,rd⟩ := ih
    have next_ := Reading.next (y := .nil a.erase) rd b w (.refl G) (.iso (.refl _)) rfl p.erased
    exact ⟨_,_,by simpa only [visits,Lambda.ParallelHistory.append_nil,w.same (fun _ _ => p.binds closed),atState] using next_⟩

/-- The graph, its actual execution, the labelled history and the marked
    source endpoint are fixed before inspecting any of the fourteen contacts. -/
theorem one_checkpoint :
    ∃ G ss a x, ∃ p : Point program G ss a x snapshot, LampingPortContinuation.script x = script ∧
      ∀ c ∈ contacts [] Admitted.frames, ∃ k q, key c.state c.positive c.negative = some k ∧
        PortHistoryDecoder.decode seed.net k = some q ∧
        (∃ ps, ∃ h : History program q ps snapshot,
          Reading (visits p.projected.graph_trace q) a x h (atState program snapshot q)) ∧
        BindingChoice.select (atState program snapshot q).visible = some c.answer := by
  obtain ⟨G,ss,a,x,p,exactScript⟩ := LampingExactFamilyReplay.point closed complete_family ran
  refine ⟨G,ss,a,x,p,exactScript,?_⟩
  intro c mem
  obtain ⟨k,q,named,dec,bit⟩ := Admitted.snapshot_selection mem
  exact ⟨k,q,named,dec,visit_read p q,same_table q ▸ bit⟩

theorem certificate : TerminalReportTables.Decisions meaning place program Admitted.frames Admitted.lastState := by
  obtain ⟨G,ss,a,x,p,exactScript,all_⟩ := one_checkpoint
  refine ⟨Admitted.certificate.raw,Admitted.stops.1,?_⟩
  intro c mem
  obtain ⟨k,q,named,dec,⟨ps,h,rd⟩,bit⟩ := all_ c mem
  have graph : Selects raw program seed.net k c.answer :=
    ⟨script,_,⟨q,dec,G,visits p.projected.graph_trace q,a,x,ps,snapshot,h,_,exactScript,rd,.inl rfl⟩,bit⟩
  obtain ⟨old,found,choices⟩ := Admitted.certificate.choices c mem
  cases Option.some.inj (named.symm.trans found)
  have pick := ActualPortReports.confirm closed ((choices _).mpr rfl) graph
  exact ⟨_,named,fun b => ⟨fun other => PositiveReportSupport.consistent _ other pick,fun e => e ▸ pick⟩⟩

theorem accepted : Trace (Fires (reader meaning) program) Admitted.frames seed Admitted.lastState := certificate.paths.2

/-- Every maximal schedule of this placed input under the confirmed graph
    reader has exactly 112 native interactions, and the terminal observation
    agrees with Flatency's untyped lambda normal form. -/
theorem maximal (path : MaximalRun (Unlabelled (Fires (reader meaning) program)) seed out) :
    ∃ z, out = some (112,z) ∧ Readback.graphRoot? (graphOf z.net) = some Admitted.value ∧
      ∀ v, ResidualRequestReadback.observation.denotes z v ↔ LampingProjection.LampingResult program v := by
  obtain ⟨z,fin,graph⟩ := certificate.maximal closed path
  have seen := (congrArg Readback.graphRoot? graph).trans Admitted.stops.2.2
  refine ⟨z,by simpa only [Admitted.frames,List.length_reverse,Admitted.stops.2.1] using fin,seen,?_⟩
  intro v
  change RetainedRoot.atRoot _ _ _ ↔ _
  rw [LampingProjection.lampingResult_iff closed]
  simp only [RetainedRoot.atRoot,seen]
  exact ⟨fun eq => eq ▸ Admitted.normalized,fun nf => Admitted.normalized.unique nf⟩

/-- At the named first encounter the all-COMM schedule has already made a
    choice excluded by every actual graph report. -/
theorem first_no_comm : ¬ Selects meaning program seed.net firstName false := by
  intro selected
  have old := PositiveReportSupport.ann_iff.mp ((PortHistoryExposure.first_choice true).mpr rfl)
  exact old.2 (ActualPortReports.off_to_source closed (PositiveReportSupport.comm_off (PositiveReportSupport.forget selected)))

/-- The same reachable three-round snapshot also supplies affirmative ANN
    evidence at the very key where the all-COMM driver first went wrong. -/
theorem first_choice (b : Bool) : Selects meaning program seed.net firstName b ↔ b = true := by
  obtain ⟨_,_,_,_,p,_,_⟩ := one_checkpoint
  have ann : Selects raw program seed.net firstName true :=
    ⟨_,_,ActualPortReports.snapshot p closed _ first_decoded,by decide +kernel⟩
  have agreed := ActualPortReports.confirm closed ((PortHistoryExposure.first_choice true).mpr rfl) ann
  exact ⟨fun other => PositiveReportSupport.consistent _ other agreed,fun e => e ▸ agreed⟩

/-- A graph COMM always supplies a source COMM. This implication is enough
    for this particular bad prefix, since its oracle committed only COMM. -/
theorem rejected : ¬ Trace (Fires (reader meaning) program) stop.past.reverse seed stop := by
  intro allowed
  apply PortHistoryTraceExample.rejected
  rw [PortHistoryTrace.graph_fires closed]
  apply SourceTableSemantics.realize (PortHistoryExposure.native 49)
  intro c mem
  have provided := SourceReportSchedules.explained allowed c mem
  obtain ⟨xs,w,⟨k,named,rawReport⟩,bit⟩ := provided
  rw [SharedInputGraphSpec.named _ named]
  have chosen : Selects meaning program c.state.initialNet k c.answer := ⟨xs,w,rawReport,bit⟩
  have off : false = c.answer := (TraceContactCommit.realized (PortHistoryExposure.native 49) c mem).2
  rw [← off] at chosen ⊢
  apply PositiveReportSupport.comm_iff.mpr
  obtain ⟨ys,v,r,hit⟩ := PositiveReportSupport.forget chosen
  exact ⟨ys,v,ActualPortReports.to_source closed r,hit⟩

end S8S10.PortOrigin.ActualPortTraceExample
