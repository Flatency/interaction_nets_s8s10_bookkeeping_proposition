import S8S10.FamilyPortReports
import S8S10.PortHistoryContinuation
import S8S10.CompleteFamilyScript

namespace S8S10.PortOrigin.FamilyWindowExample

open Lamping
open Lambda (ParallelHistory CompleteDerivation)
open CompleteFamilyScript (path verify)
open LampingProjection (encode)
open LampingExactFamilyReplay (blocks)
open FamilyWindowCuts (Boundaries)
open PortHistory (History sourceRead Window)
open PortHistoryGraphWindows (Visits Reading)
open FiniteSourceHistory (run)
open GroupedSelfLive (src cut)
open GateOperandSource (tickets operandVar row)

/-- The finite checker verifies the supplied order and maximality of every
    requested round. This version retains their separate boundaries. -/
theorem verify_rounds {mid : Lambda.Term} (prior : ParallelHistory srcTerm mid) (full : CompleteDerivation prior)
    (ok : verify srcTerm mid prior.derivation.paths rounds = true) :
    ∃ dst, ∃ z : ParallelHistory srcTerm dst, CompleteDerivation z ∧ blocks z = blocks prior ++ rounds.map (List.map path) := by
  induction rounds generalizing mid with
  | nil => exact ⟨_,prior,full,by simp⟩
  | cons cuts rest ih =>
    cases hit : CompleteFamilyScript.round srcTerm mid prior.derivation.paths (cuts.map path) with
    | none => simp [verify,hit] at ok
    | some piece =>
      let next := prior.append (.single piece.step)
      have complete : CompleteDerivation next :=
        .step full (LampingProjection.whole_of_familyAt prior piece.selected piece.family piece.step)
      have seq : next.derivation.paths = prior.derivation.paths ++ cuts.map path := by
        rw [ParallelHistory.derivation_append,ParallelHistory.single_derivation]
        exact congrArg (prior.derivation.paths ++ ·) piece.paths
      obtain ⟨dst,z,whole,order⟩ := ih next complete (by rw [seq]; simpa [verify,hit] using ok)
      refine ⟨_,_,whole,?_⟩
      simpa only [next,LampingExactFamilyReplay.blocks_append,ParallelHistory.single,blocks,piece.paths,List.map_cons,
        List.append_assoc,List.cons_append,List.nil_append] using order

def tailCuts := [cut false false,cut true true,cut false true,cut true false]
abbrev old := History.start (.operand tickets) SparseGroupedSource.ran
abbrev lastWindow := Window.body (GateChildOrigin.twins tickets)
set_option maxRecDepth 100000 in
theorem leg : run GateOperandSource.snapshot tailCuts = some GroupedResidualSource.snapshot := by decide +kernel
abbrev history := old.cross false lastWindow leg

/-- A single genuine graph execution has two observation sites. The first
    reads a variable on the left column, a later copy is on the right,
    and the previous position is now observed to be empty. -/
theorem graph_change :
    ∃ (M G : LampingReferenceFactor.GraphFor src) (ss ds : List AG.Schema),
      AG.GraphTrace (LampingReferenceFactor.initial src) M ss ∧ AG.GraphTrace M G ds ∧
      let t₀ := (Window.operand tickets).graph (LampingProjection.AccessBinds M.net (.inl ())) src GateOperandSource.snapshot
      let t₁ := t₀.extend (lastWindow.graph (LampingProjection.AccessBinds G.net (.inl ())) src GroupedResidualSource.snapshot) GateOperandSource.snapshot false
      t₀.visible true false = some [(operandVar true false,row true)] ∧
      t₁.visible true true = some [(GroupedResidualSource.captured false true,row true)] ∧ t₁.visible true false = some [] := by
  let firstRounds := [[Source.innerRedex],[([] : Source.Addr)]]
  let rounds := firstRounds ++ [tailCuts]
  have ok : verify (encode src) (encode src) [] rounds = true := by decide +kernel
  obtain ⟨dst,req,whole,bs⟩ := verify_rounds (.nil (encode src)) (.nil _) ok
  have split : blocks req = firstRounds.map (List.map path) ++ [tailCuts.map path] := bs
  have pre : run (FiniteSourceHistory.initial src) (FamilyWindowCuts.paths (firstRounds.map (List.map path))) =
      some GateOperandSource.snapshot := SparseGroupedSource.ran
  have later : run GateOperandSource.snapshot (FamilyWindowCuts.paths [tailCuts.map path]) =
      some GroupedResidualSource.snapshot := leg
  obtain ⟨M,G,ss,ds,a,b,x,y,one,between,two,_,_⟩ := FamilyWindowCuts.two_points GroupedSelfLive.closed req whole split pre later
  refine ⟨M,G,ss,ds,one.projected.graph_trace,between.graph_trace,?_⟩
  dsimp only
  rw [(Window.operand tickets).same (fun _ _ => one.binds GroupedSelfLive.closed),lastWindow.same (fun _ _ => two.binds GroupedSelfLive.closed)]
  have holds := PortHistoryContinuation.GateExample.changed_column
  exact ⟨holds.2.1,holds.2.2.1,holds.2.2.2.1⟩

end S8S10.PortOrigin.FamilyWindowExample

