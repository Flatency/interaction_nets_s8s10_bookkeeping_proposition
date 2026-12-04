import S8S10.EagerCopyPortConstruction
import S8S10.ThreeUseSourceCompletion

namespace S8S10.PortOrigin.ReferenceCoverageVerdict

open ThreeUseLocalDomain (source closed)
open EagerCopyPortConstruction (ports)
open LampingCommCriterion (reader reports)
open SourceTableSemantics (Fires Justifies)
open ReachableSourceReference (closedInputs FrozenHalt)

/-- Copy the identity at the upper fork of the three occurrences of x in
    (λx. (x x) x) (λz. z), after rotating the root demand and firing β. -/
def moves : List Trace.Move :=
  [⟨1,0,.lapp,.nfrcNeg⟩, ⟨2,8,.lam,.app⟩, ⟨7,5,.lam,.dupNeg⟩]

def meeting := Trace.runScript (refInit allLAPP source) moves

theorem reachable (o : Oracle) : Schedule.Steps (RefStep o) 3 (refInit allLAPP source) meeting :=
  Trace.script_reachable o _ moves (by decide +kernel)

theorem prefix_run (R : SourceTableSemantics.Reader) :
    Schedule.Trace (Fires R source) meeting.past.reverse (refInit allLAPP source) meeting := by
  obtain ⟨fs,tr,_⟩ := (reachable (FixedReference.oracle false)).labels
  have history : meeting.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace tr
  have eq : fs = meeting.past.reverse := by simp [history]
  subst fs
  exact FrozenExpansionTransfer.report_trace tr (by decide +kernel)

theorem live : HistoryOracle.LiveFan meeting 12 13 := by decide +kernel

def site : SourceDecisionView.Site (reader ports) closedInputs :=
  ⟨allLAPP,source,closed,meeting.past.reverse,meeting,12,13,prefix_run _,live⟩

/-- The two fronts are the binder and body outputs of the very same
    lambda-copy patch. Its negative input was the compiler's upper fork. -/
def copyKey : CompleteMeetingKeys.Key :=
  let obj := TotalProducerHistory.Tree.input (CompiledSiteNames.Name.site [.arg] .syntax)
  let fork := TotalProducerHistory.Tree.input (CompiledSiteNames.Name.site [.fn] (.fork []))
  let act := actionOf .lam .dupNeg false
  (.output act 2 obj fork, .output act 3 obj fork)

theorem named : CompleteMeetingKeys.key source meeting 12 13 = some copyKey := by decide +kernel

/-- Dispatch on these producer trees already fails before inspecting the
    proposed source script or marked snapshot. This covers arbitrary lengths. -/
theorem missing_arms (xs : List Source.Addr) (s : Development.Marked) (i : Bool) :
    ports source meeting.initialNet true copyKey.1 xs s i = none ∧
      ports source meeting.initialNet false copyKey.2 xs s i = none := ⟨rfl,rfl⟩

/-- All four entries are unobserved on every raw report at this contact. -/
theorem raw_cells (h : CommRowSourceHistory.reports ports source meeting.initialNet copyKey xs w)
    (i j : Bool) : w i j = none := by
  obtain ⟨s,_,rfl⟩ := (CommRowSourceHistory.base_reports (p := copyKey.1) (n := copyKey.2)
    (by rfl) (by rfl)).mp h
  simp [CompletePortLamping.table,CompletePortLamping.ports,(missing_arms xs s i).1]

theorem no_choice (d : Bool) : ¬ Justifies (reader ports) source meeting 12 13 d := by
  intro h
  obtain ⟨xs,w,raw,pick⟩ := BindingReportSupport.forget ((CompleteKeyDecisions.at_key named).mp h)
  have seen := ((BindingChoice.select_eq_some_iff w d).mp pick).1 false false
  rw [raw_cells raw false false] at seen
  contradiction

/-- Extending any upstream AG prefix cannot supply a native report for this site. -/
theorem no_graph_answer {g : LampingReferenceFactor.GraphFor site.term}
    (pre : Lamping.AG.GraphTrace (LampingReferenceFactor.initial site.term) g ss) :
    ¬ LampingCommCriterion.graphAnswer ports site pre := by
  intro ans
  obtain ⟨d,yes⟩ := (LampingCommCriterion.graph_answer_iff site pre).mp ans
  exact no_choice d yes

theorem not_graphCoverage : ¬ LampingCommCriterion.GraphCoverage ports :=
  fun cover => no_graph_answer (Lamping.AG.GraphTrace.refl _) (cover site (.refl _))

/-- The witness also rules out a whole-net halt on *any* admitted schedule.
    A hypothetical halt would account for the waiting pair on this prefix. -/
theorem no_halt : ¬ FrozenHalt (reader ports) source := by
  rintro ⟨fs,z,run,stopped⟩
  have halt : CompleteKeySpecification.Halt (reports ports) allLAPP source fs z :=
    ⟨run,(ref_terminal_iff _ _).mp ((ReferenceCertificate.stopped_iff (FixedReference.oracle false) z).mp stopped)⟩
  have unique := (SourceTraceDecisions.checks run).mp (SourceTraceDecisions.checks_of_consistent
    (fun a b => BindingReportSupport.unique a b) run)
  obtain ⟨_,d,_,answer,_⟩ := SourceTraceMeetings.find closed halt unique (prefix_run _) live
  exact no_choice d ((answer d).mpr rfl)

/-- At the same native pair the grouped reading retains the three lexical
    identity wires. Every nonempty legal source script gives ANN. -/
theorem grouped_at_meeting :
    ThreeUseSourceCompletion.residual meeting 12 13 = some true ∧
      ∀ xs, xs ≠ [] → ∀ s, FiniteSourceHistory.run (FiniteSourceHistory.initial source) xs = some s →
        BindingChoice.select (ThreeUseResidualBindings.readEncounterWindow
          (ThreeUseResidualBindings.savedFirst xs) meeting.past 12 13) = some true := by
  obtain ⟨_,_,hit,_,every⟩ := ThreeUseSourceCompletion.at_pair (reachable _) live
  exact ⟨hit,every⟩

end S8S10.PortOrigin.ReferenceCoverageVerdict
