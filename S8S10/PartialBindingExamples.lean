import S8S10.PartialBindingPaths
import S8S10.FirstCommSeed
import S8S10.NonNormalizingSourceExamples

namespace S8S10.PortOrigin.PartialBindingExamples

open Lamping
open PartialBindingPaths (Tree snapshot stable owner_at never_reads)
open LampingTerminalPaths (rootCursor referenceKeys)
open GroupedRequestMachine (erase)
open LampingProjection (encode direction)
open Schedule (Steps)
open RepeatedSource (source)
open InterleavedErasureCollision (rows columns rowsEnd columnsEnd rowsNF columnsNF)

private def headStep := FiniteSourceHistory.step (FiniteSourceHistory.initial source) []
private theorem contracts : headStep.isSome := by decide
private def residual := headStep.get contracts
private def headPath : Source.Addr := [.body,.fn,.fn]
private def partialHead : Tree := .lam (.app (.app (.var 0) .hole) .hole)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The recorded COMM and the two propagations through lambdas have taken
    place. Either scheduling of the two initial calls exposes h while both
    arguments are blocked. Compare the physical records to one reachable
    Lamping graph for the still reducible source reduct. -/
theorem repeated :
    ∃ target : AG.ActualNet (AG.Boundary (encode source)), ∃ schemas,
      AG.GraphTrace (AG.ActualNet.initial (encode source)) target schemas ∧
      AG.Matches target.net (.inl ()) (encode residual.erase) ∧ residual.erase.normal = false ∧
      ∀ alt, let raw := FirstCommSeed.afterSpreads alt
        let names := GroupedStackOrder.keyAt raw
        let cursor := rootCursor GroupedStackOrder.Key
        (∃ fs, Schedule.Trace GroupedReferenceProjection.Framed fs
          (GroupedRequestMachine.init RepeatedTrace.placement source) raw ∧ fs.length = 23) ∧
        (∀ k, LineageRootObservation.read (erase raw) names k cursor = none) ∧
        (∀ k, 24 ≤ k → NativeBindingProbe.owner (erase raw) names k cursor headPath = some []) ∧
        ∀ b, (∃ k, NativeBindingProbe.owner (erase raw) names k cursor headPath = some b) ↔
          ∃ edges, LampingBindingCursor.LexicalLoop target.net (.inl ()) headPath b edges := by
  have turn : FiniteSourceHistory.step (FiniteSourceHistory.initial source) [] = some residual :=
    (Option.some_get contracts).symm
  obtain ⟨target,schemas,_,trace,matching⟩ := LampingProjection.realize_first RepeatedCoverageFrontier.closed turn
  refine ⟨target,schemas,trace,matching,by decide,fun alt => ?_⟩
  dsimp only
  have seen : snapshot (erase (FirstCommSeed.afterSpreads alt)) (GroupedStackOrder.keyAt (FirstCommSeed.afterSpreads alt))
      24 (rootCursor _) = some partialHead := by cases alt <;> decide +kernel
  have fits : partialHead.fits residual.erase = true := by decide
  have exposed : partialHead.shape (headPath.map direction) = some (.var 0) := rfl
  have later := FirstCommSeed.both_spreads alt
  have run := (FirstCommSeed.physical alt).append later.1
  refine ⟨⟨_,run,by cases alt <;> decide +kernel⟩,never_reads seen rfl,fun k more =>
    (owner_at seen fits exposed more).trans (by decide),fun b => ?_⟩
  rw [← LampingBindingCursor.binding_iff matching]
  exact PartialBindingPaths.owner_iff seen fits exposed

private def divergent := NonNormalizingSourceExamples.program (.lam (.var 0))
private def demandMoves : List Trace.Move :=
  [⟨1,0,.lam,.nfrcNeg⟩,⟨2,14,.lapp,.nfrcNeg⟩,⟨3,15,.lapp,.app⟩,
   ⟨13,17,.nfrcPos,.app⟩,⟨21,18,.nfrcPos,.app⟩,⟨24,16,.nfrcPos,.nfrcNeg⟩]

/-- For λh.(h I) Ω this partial read exists even though no source normal
    form exists. The independent source trace really contracts Ω once. -/
theorem no_normal_form (o : Oracle) :
    let initial := refInit allLAPP divergent
    let r := Trace.runScript initial demandMoves
    let c := rootCursor Lineage.Request
    (∀ nf, ¬ divergent.NormalFormOf nf) ∧ Steps (RefStep o) 6 initial r ∧
    (∀ k, LineageRootObservation.read r.net (referenceKeys r) k c = none) ∧
    (∀ k, 12 ≤ k → NativeBindingProbe.owner r.net (referenceKeys r) k c headPath = some []) ∧
    ∃ target : AG.ActualNet (AG.Boundary (encode divergent)), ∃ schemas,
      AG.GraphTrace (AG.ActualNet.initial (encode divergent)) target schemas ∧
      LampingProjection.FirstExposure (encode divergent) [.body,.arg] target schemas ∧
      ∀ b, (∃ k, NativeBindingProbe.owner r.net (referenceKeys r) k c headPath = some b) ↔
        ∃ edges, LampingBindingCursor.LexicalLoop target.net (.inl ()) headPath b edges := by
  let seed := refInit allLAPP divergent
  let r := Trace.runScript seed demandMoves
  have seen : snapshot r.net (referenceKeys r) 12 (rootCursor _) = some partialHead := by decide +kernel
  have fits : partialHead.fits divergent = true := by decide
  have exposed : partialHead.shape (headPath.map direction) = some (.var 0) := rfl
  let cut := FiniteSourceHistory.step (FiniteSourceHistory.initial divergent) [.body,.arg]
  have existsCut : cut.isSome := by decide
  have turn := (Option.some_get existsCut).symm
  have matchesInput : (cut.get existsCut).erase = divergent := rfl
  have closed : divergent.Closed := by
    simp [divergent,NonNormalizingSourceExamples.program,ReferenceExamples.omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  obtain ⟨target,schemas,event,path,matching⟩ := LampingProjection.realize_first closed turn
  rw [matchesInput] at matching
  exact ⟨NonNormalizingSourceExamples.no_nf _,Trace.script_reachable o seed demandMoves (by decide +kernel),
    never_reads seen rfl,fun k more => (owner_at seen fits exposed more).trans (by decide),
    target,schemas,path,event,fun b => (PartialBindingPaths.owner_iff seen fits exposed).trans
      (LampingBindingCursor.binding_iff matching)⟩

private def previous (r : RefState) : RefState :=
  match r.past with
  | [] => r
  | f :: past => ⟨f.before,past⟩

private theorem previous_reached {start stop : RefState} (run : Steps (RefStep o) (k+1) start stop) :
    Steps (RefStep o) k start (previous stop) ∧ RefStep o (previous stop) stop := by
  induction k generalizing start with
  | zero =>
    cases run with
    | cons edge tail =>
      cases tail
      obtain ⟨_,h⟩ := edge
      cases h
      exact ⟨.nil,⟨_,.fire ‹_› ‹_›⟩⟩
  | succ k ih =>
    cases run with
    | cons edge tail =>
      obtain ⟨pre,last⟩ := ih tail
      exact ⟨.cons edge pre,last⟩

/-- The variable queried in each net at step 18 is observable before the
    whole tree is readable. Its owner in the other source is different.
    At step 17 both source trees still fit the two incomplete readings. -/
theorem interleaved (o : Oracle) (column : Bool) :
    let t := if column then columns else rows
    let v := if column then columnsNF else rowsNF
    let other := if column then rowsNF else columnsNF
    let last := if column then columnsEnd else rowsEnd
    let r := previous last
    let early := previous r
    let path := if column then InterleavedErasureCollision.leaf else [.body,.body,.body,.arg,.fn,.arg]
    let c := rootCursor Lineage.Request
    Steps (RefStep o) 17 (refInit (fun _ => true) t) early ∧ RefStep o early r ∧ RefStep o r last ∧
    (∃ tr, snapshot early.net (referenceKeys early) 24 c = some tr ∧ tr.fits v = true ∧ tr.fits other = true) ∧
    (∃ tr, snapshot r.net (referenceKeys r) 24 c = some tr ∧ tr.fits v = true ∧ tr.fits other = false) ∧
    (∀ k, LineageRootObservation.read r.net (referenceKeys r) k c = none) ∧
    ∀ k, 24 ≤ k → NativeBindingProbe.owner r.net (referenceKeys r) k c path = Source.binderAt v path ∧
      NativeBindingProbe.owner r.net (referenceKeys r) k c path ≠ Source.binderAt other path := by
  let last := if column then columnsEnd else rowsEnd
  let t := if column then columns else rows
  let v := if column then columnsNF else rowsNF
  let other := if column then rowsNF else columnsNF
  let r := previous last
  let early := previous r
  let path : Source.Addr := if column then InterleavedErasureCollision.leaf else [.body,.body,.body,.arg,.fn,.arg]
  let inspect := fun (s : RefState) => snapshot s.net (referenceKeys s) 24 (rootCursor _)
  have full : Steps (RefStep o) 19 (refInit (fun _ => true) t) last := by
    cases column
    · exact (InterleavedErasureCollision.reference_runs o).1
    · exact (InterleavedErasureCollision.reference_runs o).2.2.1
  obtain ⟨pre,lastStep⟩ := previous_reached full
  obtain ⟨first,next⟩ := previous_reached pre
  let old := (inspect early).getD .hole
  let now := (inspect r).getD .hole
  have a : inspect early = some old := by cases column <;> decide +kernel
  have b : inspect r = some now := by cases column <;> decide +kernel
  have older : old.fits v = true ∧ old.fits other = true := by cases column <;> decide +kernel
  have exposed : now.fits v = true ∧ now.fits other = false ∧ now.term? = none ∧
      now.shape (path.map direction) = some (.var 0) ∧ Source.binderAt v path ≠ Source.binderAt other path := by
    cases column <;> decide +kernel
  have hit : snapshot r.net (referenceKeys r) 24 (rootCursor _) = some now := b
  refine ⟨first,next,lastStep,⟨old,a,older⟩,⟨now,hit,exposed.1,exposed.2.1⟩,
    never_reads hit exposed.2.2.1,fun k more => ?_⟩
  have owner := owner_at hit exposed.1 exposed.2.2.2.1 more
  exact ⟨owner,owner ▸ exposed.2.2.2.2⟩

end S8S10.PortOrigin.PartialBindingExamples
