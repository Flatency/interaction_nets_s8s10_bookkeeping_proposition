import S8S10.SourceTraceDecisions

namespace S8S10.PortOrigin.SourceTraceMeetings

open SourceTableSemantics (Fires Justifies)
open Schedule (Trace Steps MaximalRun Unlabelled)
open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Halt seed decorated)
open CompleteKeyDecisions (fixed choose)
open CompleteMeetingKeys (Key key)
open SourceTraceDecisions (Unambiguous)

/-- A concrete event, including the complete history before it and the
    remaining tail. No physical identifier of the waiting site is passed as
    the identifier of the event on the other trace. -/
structure Occurs (D : Reports) (A : Placement) (t : Term) (fs : List Frame) (z : RefState) (name : Key) (d : Bool) where
  front : List Frame
  frame : Frame
  tail : List Frame
  before : RefState
  after : RefState
  split : fs = front ++ frame :: tail
  prior : Trace (Fires (reader D) t) front (refInit A t) before
  fire : Fires (reader D) t before frame after
  rest : Trace (Fires (reader D) t) tail after z
  action : frame.action = actionOf .dupPos .dupNeg d
  named : key t before frame.positiveId frame.negativeId = some name

/-- Every possible report, at its same four coordinates and for its same
    finite source history, can be transported to a concrete event of the
    witness run. Only ambiguities on the witness run have to be excluded. -/
theorem find (ct : t.Closed) (one : Halt D A t fs z) (single : Unambiguous D A t fs)
    (prefixRun : Trace (Fires (reader D) t) ps (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    ∃ name d, key t r p n = some name ∧ (∀ b, Justifies (reader D) t r p n b ↔ d = b) ∧
      ∃ e : Occurs D A t fs z name d, ∀ xs w,
        reader D t r p n xs w ↔ reader D t e.before e.frame.positiveId e.frame.negativeId xs w := by
  obtain ⟨full,agree⟩ := SourceTraceDecisions.policy_free ct one single
  have run := (SourceAllowedRuns.AgreesFrom.traces agree .nil).mp prefixRun
  obtain ⟨nm,site⟩ := CompleteMeetingKeys.total ct run.steps live
  let g := compileRoot A t
  let pick := choose D t g
  let bit := fixed D A t r p n
  obtain ⟨front,f,tail,v,u,split,pri,edge,post,act,left,right⟩ :=
    TotalProducerPolicy.fan_in_trace (g := g) (base := seed A t) (choose := pick)
      (compileRoot_wellFormed A t ct) full ((ref_terminal_iff _ _).mpr one.2) run.steps live
  have sr := RefState.initialNet_of_steps run.steps
  have sv := RefState.initialNet_of_steps pri.steps
  obtain ⟨kp,kn⟩ := CompleteMeetingKeys.key_iff.mp site
  simp only [CompleteMeetingKeys.vertex,SourcePlacementRecovery.placement,sr] at kp kn
  have atV : key t v f.positiveId f.negativeId = some nm := by
    apply CompleteMeetingKeys.key_iff.mpr
    simp only [CompleteMeetingKeys.vertex,SourcePlacementRecovery.placement,sv]
    exact ⟨left.trans kp,right.trans kn⟩
  refine ⟨nm,bit,site,fun b => CompleteKeyTraceCoverage.waiting (A := A) (pick := pick)
    ct full one.2 ((SourceTraceDecisions.checks one.1).mpr single) run.steps live b,?_,?_⟩
  · exact { front := front, frame := f, tail := tail, before := v, after := u, split := split,
            prior := (SourceAllowedRuns.AgreesFrom.traces agree .nil).mpr pri,
            fire := (agree pri.steps).mpr edge, rest := (SourceAllowedRuns.AgreesFrom.traces agree (pri.steps.snoc ⟨_,edge⟩)).mpr post,
            action := act, named := atV }
  · intro xs w
    simp only [reader,site,atV,sr,sv]

/-- All source schedules for this input have the same decorated terminal
    graph; an arbitrary observer of raw chronological histories need not. -/
theorem schedules (ct : t.Closed) (one : Halt D A t fs z) (single : Unambiguous D A t fs)
    (run : MaximalRun (Unlabelled (Fires (reader D) t)) (refInit A t) out) :
    ∃ u, out = some (fs.length,u) ∧ decorated A t u = decorated A t z ∧ graphOf u.net = graphOf z.net := by
  obtain ⟨raw,agree⟩ := SourceTraceDecisions.policy_free ct one single
  exact TotalProducerPolicy.all_schedules (g := compileRoot A t) (base := seed A t) (choose := choose D t (compileRoot A t))
    (compileRoot_wellFormed A t ct) raw.steps ((ref_terminal_iff _ _).mpr one.2) ((SourceAllowedRuns.AgreesFrom.maximal agree).mp run)

end S8S10.PortOrigin.SourceTraceMeetings
