import S8S10.LampingRelativePortReplay
import S8S10.PartialFamilyMeeting

namespace S8S10.PortOrigin.JoinedPartialFamilyExample

open Lamping
open Lambda (ParallelHistory)
open Lambda.Labelled (LTerm)
open AG (LabelledGraphProjection)
open LampingReferenceFactor (GraphFor)
open LampingPortContinuation (Point script)
open LampingProjection (encode address AccessBinds)
open LampingExactFamilyReplay (blocks)
open LampingRelativePortReplay (betaEvent)
open PartialFamilyPortCut (program cuts closed)
open PartialFamilyMeeting (long plan rows)
open FiniteSourceHistory (initial run)

private abbrev copies : List Lambda.Path := [[.fn],[.arg]]
abbrev original := LampingPortContinuation.start program
private def afterRoot := (run (initial program) [[]]).get (by decide +kernel)

private theorem root_paths (xs : List Lambda.Path) (eq : xs.map address = [[]]) : xs = [[]] := by
  cases xs with
  | nil => contradiction
  | cons p ps => cases p <;> cases ps <;> simp_all [address]

private theorem erased (raw : ParallelHistory original.erase dst)
    (known : run (initial program) (script raw) = some s) : encode s.erase = dst := by
  obtain ⟨u,ran,eq⟩ := LampingProjection.replay_history (s := initial program) raw.derivation.valid rfl
  cases Option.some.inj (known.symm.trans ran)
  exact eq

/-- The root-only checkpoint in the hypothesis below is reachable. -/
theorem root_checkpoint : ∃ (G : GraphFor program) (ss : List AG.Schema) (a : LTerm)
    (raw : ParallelHistory original.erase a.erase),
    LabelledGraphProjection (LampingReferenceFactor.initial program) G (.inl ()) ss original a raw ∧
    script raw = [[]] := by
  have legal := CompleteFamilyScript.sound (t := program) (rounds := [[[]]]) (by decide +kernel)
  obtain ⟨G,ss,a,raw,_,point,root⟩ := LampingExactFamilyReplay.point_exists closed legal
  exact ⟨G,ss,a,raw,point.projected,root⟩

/-- The decoded meeting has one four-port window. Query its bindings on the
    graph reached after both copies have been contracted. -/
noncomputable def finalTable (H : GraphFor program) : PortHistory.Table :=
  plan.last.graph (AccessBinds H.net (.inl ())) program long

/-- Every actual checkpoint projecting just the root can resume by contracting
    the function copy and then the argument copy in one graph beta. The four
    ports on that very endpoint yield the ANN report of the completed script. -/
theorem from_root {G : GraphFor program} {a : LTerm} {raw : ParallelHistory original.erase a.erase}
    (past : LabelledGraphProjection (LampingReferenceFactor.initial program) G (.inl ()) ss original a raw)
    (root : script raw = [[]]) :
    ∃ (H : GraphFor program) (ds : List AG.Schema) (b : LTerm) (tail : ParallelHistory a.erase b.erase),
      LabelledGraphProjection G H (.inl ()) ds a b tail ∧ blocks tail = [[[.fn],[.arg]]] ∧
      ds.countP betaEvent = 1 ∧ Point program H (ss ++ ds) b (raw.append tail) long ∧
      script (raw.append tail) = cuts ++ [[.arg]] ∧
      (finalTable H).visible = rows long ∧ BindingChoice.select (finalTable H).visible = some true ∧
      FamilyPortReports.raw PartialFamilyMeeting.D program PartialFamilyMeeting.seed.net PartialFamilyMeeting.name
        (cuts ++ [[.arg]]) (finalTable H).visible := by
  classical
  have atRoot := erased raw (s := afterRoot) (root ▸ (Option.some_get _).symm)
  let pair : CompleteFamilyScript.Round original.erase a.erase raw.derivation.paths copies := by
    rw [root_paths _ root,← atRoot]
    exact (CompleteFamilyScript.round original.erase (encode afterRoot.erase) [[]] copies).get (by decide +kernel)
  have whole := LampingProjection.whole_of_familyAt raw pair.selected pair.family pair.step
  have round : LampingFamilyCompletion.RoundsFrom raw (.single pair.step) :=
    .step (tail := .nil _) .nil (by simpa only [ParallelHistory.append_nil] using whole)
  have ct : Lambda.Closed original.erase := by
    simpa only [original,LampingPortContinuation.start,Lambda.Labelled.erase_initLabels] using
      (LampingProjection.index_scoped program 0).mpr closed
  let g : AG.Readback.ExecutableNet (AG.Boundary original.erase) := ⟨G,inferInstance,inferInstance⟩
  obtain ⟨H,ds,b,tail,_,continued,_,br,_⟩ := LampingRelativePortReplay.resume (g := g)
    (Lambda.Labelled.init_is_INIT _) ct past (LampingRelativePortReplay.domain ct past) (.refl _) rfl round
  have order : blocks tail = [copies] := by simpa only [ParallelHistory.single,blocks,pair.paths] using br
  have scriptTail := congrArg (List.map address) ((LampingExactFamilyReplay.blocks_flatten tail).symm.trans
    (congrArg List.flatten order))
  have full : script (raw.append tail) = cuts ++ [[.arg]] := by
    rw [LampingPortContinuation.script_append,root]
    exact congrArg ([[]] ++ ·) scriptTail
  have marked : run (initial program) (script (raw.append tail)) = some long := full ▸ (Option.some_get _).symm
  have point : Point program H.graph (ss ++ ds) b (raw.append tail) long :=
    ⟨LampingPortContinuation.append past continued,marked,erased _ marked⟩
  have same : finalTable H.graph = GeneralPortSnapshots.atState program long plan :=
    plan.last.same (fun _ _ => point.binds closed)
  refine ⟨H.graph,ds,b,tail,continued,order,by rw [LampingRelativePortReplay.event_count continued,order]; rfl,
    point,full,congrArg PortHistory.Table.visible same,?_,?_⟩
  · rw [same]
    change BindingChoice.select (rows long) = some true
    decide +kernel
  · rw [same]
    exact (FamilyPortReports.exact closed).mp
      (full ▸ ActualPortReports.snapshot point closed plan PartialFamilyMeeting.parsed)

end S8S10.PortOrigin.JoinedPartialFamilyExample
