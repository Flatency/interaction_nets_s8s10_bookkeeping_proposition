import S8S10.LampingPortAccess
import S8S10.RepeatedNewbornObservation
import S8S10.RepeatedCoverageFrontier
import S8S10.OpenHistoryWire
import S8S10.OpenPlacementResult

namespace S8S10.PortOrigin.LampingProjection

open Lamping
open Source (Addr)
open FiniteSourceHistory (run initial)
open RepeatedNewbornObservation (SavedAt)
open RepeatedBinderHistory (expected Exposes)

/-- Observe a residual by compiling its ordinary term with Flatency's compiler.
    This construction makes no choice of graph reductions to reach the residual. -/
def canonicalBinds (t : Term) (v b : Addr) : Prop :=
  AccessBinds (AG.encode 0 (encode t)).net (.inl ()) v b

theorem canonicalBinds_iff (closed : t.Closed) :
    canonicalBinds t v b ↔ Source.binderAt t v = some b :=
  accessBinds_iff _ _ (AG.encode_closed_matches _ ((index_scoped t 0).mpr closed) 0)

private theorem residual_closed (closed : t.Closed) (ran : run (initial t) ps = some s) :
    s.erase.Closed :=
  (FiniteSourceHistory.reach_of_run ran).erase.scoped (by
    simpa only [FiniteSourceHistory.initial_erase] using closed)

/-- The graph query identifies the binding lambda of the column variable.
    Source marks then compare that lambda across independently exposed calls. -/
def observedOwner (a : SavedAt xs i) (b : SavedAt ys j) (use : Bool) : Prop :=
  let v := b.window.atPath ++ (expected j use).occurrence
  (RepeatedSource.markAt b.term v).map Development.Mark.origin = some (RepeatedSource.siteX use) ∧
  ∃ owner mark, canonicalBinds b.term.erase v owner ∧
    RepeatedSource.markAt a.term a.window.atPath = some mark ∧ RepeatedSource.markAt b.term owner = some mark

theorem repeated_owner (left : Exposes xs) (right : Exposes ys)
    (a : SavedAt xs i) (b : SavedAt ys j) (use : Bool) :
    observedOwner a b use ↔ i = j := by
  simpa only [observedOwner,RepeatedNewbornObservation.SharesOwner,
    canonicalBinds_iff (residual_closed RepeatedCoverageFrontier.closed b.ran)] using
    RepeatedNewbornObservation.sharesOwner_iff left right a b use

/-- All four open-example cells have a witness. Changing the proposed
    enclosing copy while keeping the use fixed changes the answer. -/
theorem open_owner (i j k : Bool) :
    canonicalBinds Source.developed (Source.openOccurrence i j) (Source.copyY k) ↔ i = k :=
  (canonicalBinds_iff (Source.developInnerThenOuter.scoped OpenPlacementResult.closed)).trans
    (Source.openMatches i j k)

/-- Applies also to a socket observed through one further substitution.
    Keep both occurrence marks and the same source script prefix. -/
theorem open_wire (plan : OpenEncounterHistory.Encounter)
    (cell : plan.read g pair scripts i j = some ws) (mem : z ∈ ws) :
    ∃ side ps rest extra s v b, scripts side = ps ++ rest ∧ extra.length ≤ 1 ∧
      run OpenLocalHistory.initial (ps ++ extra) = some s ∧ canonicalBinds s.erase v b ∧
      RepeatedSource.markAt s v = some z.1 ∧ RepeatedSource.markAt s b = some z.2 := by
  obtain ⟨side,ps,rest,extra,s,v,b,split,len,ran,bound,leaf,owner⟩ := OpenHistoryWire.lexical plan cell mem
  exact ⟨side,ps,rest,extra,s,v,b,split,len,ran,
    (canonicalBinds_iff (residual_closed OpenPlacementResult.closed ran)).mpr bound,leaf,owner⟩

end S8S10.PortOrigin.LampingProjection
