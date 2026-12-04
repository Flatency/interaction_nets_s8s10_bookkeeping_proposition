import S8S10.GroupedSelfBlocked

namespace S8S10.PortOrigin.GroupedReferenceObligation

open GroupedSelfLive (src place meeting nf)
open GroupedSelfConsequences (last seed)
open GroupedSelfBlocked (stop p n)
open SourceTableSemantics (Reader Justifies Fires)
open ReachableSourceReference (closedInputs TerminalResult)
open SourceDecisionView (Covered Site)

set_option maxRecDepth 100000

/-- Only the decision at (20,25) can constrain the 35-step ANN trace. -/
theorem ann_trace_if {R : Reader} (yes : Justifies R src meeting 20 25 true) :
    Schedule.Trace (Fires R src) (GroupedSelfConsequences.frames true) seed (last true) := by
  apply (GroupedSelfLive.legal R).append
  refine .cons ?_ (SourceTableSemantics.realize (GroupedSelfConsequences.native_tail true) ?_)
  · obtain ⟨raw,_⟩ := GroupedSelfLive.fire true
    refine ⟨raw,fun b bit => ?_⟩
    have eq : true = b := Option.some.inj bit
    exact eq ▸ yes
  · intro c mem
    change c ∈ TraceSourceJoin.contacts (GroupedSelfConsequences.after true).past (GroupedSelfConsequences.tailFrames true) at mem
    have none_ : TraceSourceJoin.contacts (GroupedSelfConsequences.after true).past (GroupedSelfConsequences.tailFrames true) = [] := rfl
    simp [none_] at mem

/-- Sound terminal readback alone excludes ANN. Normalization and its
    uniqueness come from the concrete source term. -/
theorem excludes_ann {R : Reader} (roots : TerminalResult R obs) (wrong : ¬ obs.denotes (last true) nf) :
    ¬ Justifies R src meeting 20 25 true := by
  intro yes
  let o : Oracle := fun _ _ _ => true
  have halt := (ReferenceCertificate.stopped_iff o (last true)).mpr
    ((ref_terminal_iff o _).mpr (GroupedSelfConsequences.terminal true))
  obtain ⟨v,seen,right⟩ := roots GroupedSelfLive.closed (ann_trace_if yes) halt
  have eq := GroupedSelfLive.normalized.unique ((LampingProjection.lampingResult_iff GroupedSelfLive.closed).mp right)
  exact wrong (eq.symm ▸ seen)

/-- Coverage at closed inputs forces COMM at the first pair. At the
    31-step state both live residual pairs require at least one answer. -/
theorem required {R : Reader} (covered : Covered R closedInputs) (roots : TerminalResult R obs)
    (wrong : ¬ obs.denotes (last true) nf) :
    (∀ d, Justifies R src meeting 20 25 d ↔ d = false) ∧
    ∀ b, ∃ d, Justifies R src stop (p b) (n b) d := by
  let first : Site R closedInputs := ⟨place,src,GroupedSelfLive.closed,meeting.past.reverse,
    meeting,20,25,GroupedSelfLive.legal R,GroupedSelfLive.live⟩
  obtain ⟨d,firstOk⟩ := covered first
  have no := excludes_ann roots wrong
  have comm : Justifies R src meeting 20 25 false := by
    cases d with
    | false => exact firstOk
    | true => exact (no firstOk).elim
  refine ⟨fun d => ?_,fun b => ?_⟩
  · cases d <;> simp [comm,no]
  · let late : Site R closedInputs := ⟨place,src,GroupedSelfLive.closed,GroupedSelfBlocked.frames,stop,
      p b,n b,GroupedSelfBlocked.path_if R comm,GroupedSelfBlocked.live b⟩
    exact covered late

/-- These three site requirements apply to every covered reader whose
    terminal observations use the retained request readback. -/
theorem retained {R : Reader} (covered : Covered R closedInputs)
    (roots : TerminalResult R ResidualRequestReadback.observation) :
    (∀ d, Justifies R src meeting 20 25 d ↔ d = false) ∧
    ∀ b, ∃ d, Justifies R src stop (p b) (n b) d :=
  required covered roots (GroupedSelfConsequences.no_denotation nf)

end S8S10.PortOrigin.GroupedReferenceObligation
