import S8S10.AmbientCopyRead

namespace S8S10.PortOrigin.AmbientCopyObservation

open GroupedRequestMachine (Record Node erase)
open GroupedStackOrder (Key)
open AmbientCopyRead (record enclosing read)
open Readback (mate label view)

private theorem enclosing_map {g h : Net Node} {f : Nat → Nat}
    (records : ∀ n, record h (f n) = record g n) (env : List Nat) :
    enclosing h (env.map f) = enclosing g env := by
  simp [enclosing,List.filterMap_map,Function.comp_def,records]

/-- Transport a cursor through a change of node names. Its ambient histories
    use source addresses and stay equal when the enclosing node IDs change. -/
theorem transport {g h : Net Node} {f : Nat → Nat} (inj : Function.Injective f)
    (wire : ∀ e, mate (erase h) (renameEndpoint f e) = (mate (erase g) e).map (renameEndpoint f))
    (tag : ∀ n, label (erase h) (f n) = label (erase g) n)
    (records : ∀ n, record h (f n) = record g n) (k : Nat) (env : List Nat)
    (st : FanContext.Context Key) (sink : Endpoint) :
    read h k (env.map f) st (renameEndpoint f sink) = read g k env st sink := by
  induction k generalizing env st sink with
  | zero => rfl
  | succ k ih =>
    simp only [AmbientCopyRead.read,Readback.view_transport wire tag]
    cases view (erase g) sink with
    | binder n =>
      have result := congrArg (Option.map Term.var) (Readback.idx_rename (fun eq => inj eq) env n)
      simpa only [Readback.View.rename,List.idxOf?_eq_map_finIdxOf?_val,Option.map_map,Function.comp_def] using result
    | abstraction n =>
      simp only [Readback.View.rename]
      rw [show (f n :: env.map f) = (n :: env).map f from rfl,
        show Endpoint.port (f n) 2 = renameEndpoint f (.port n 2) from rfl,ih]
    | application l r => simp only [Readback.View.rename,ih]
    | follow p =>
      cases p with
      | pin => rfl
      | port n slot =>
        cases slot with
        | succ => rfl
        | zero =>
          rw [GroupedKeyedObservation.branch_map wire sink]
          simp only [Readback.View.rename,renameEndpoint,records,enclosing_map records]
          congr 1
          funext q
          exact ih env _ (.port n 0)
    | stuck =>
      simp only [Readback.View.rename,wire]
      cases mate (erase g) sink with
      | none => rfl
      | some p =>
        cases p with
        | pin => rfl
        | port n slot =>
          cases slot with
          | succ => rfl
          | zero =>
            simp only [Option.map_some,renameEndpoint,tag,records,enclosing_map records]
            congr 1
            funext _
            congr 1
            funext _
            congr 1
            funext br
            exact ih env br.2 (.port n _)

private theorem root_eq {g h : Net Node} (wire : ∀ e, mate (erase h) e = mate (erase g) e)
    (tag : ∀ n, label (erase h) n = label (erase g) n) (records : ∀ n, record h n = record g n) (k : Nat) :
    read h k [] (fun _ => []) (.pin 0) = read g k [] (fun _ => []) (.pin 0) := by
  have names : renameEndpoint id = id := by funext e; cases e <;> rfl
  apply transport (f := id) Function.injective_id (tag := tag) (records := records) (env := []) (sink := .pin 0)
  intro e
  simpa [names] using wire e

/-- Only node lists with unique IDs have an unambiguous record lookup.
    Compiled reachable graphs satisfy this condition. -/
private def rawAt (g : Net Node) (k : Nat) :=
  if (g.nodes.map Prod.fst).Nodup then read g k [] (fun _ => []) (.pin 0) else none

private theorem invariant (p : Presentation g h) (k : Nat) : rawAt g k = rawAt h k := by
  have ids : (g.nodes.map Prod.fst).Nodup = (h.nodes.map Prod.fst).Nodup :=
    congrArg ReachableNodeIds.graphUnique (Quot.sound p)
  unfold rawAt
  by_cases nd : (g.nodes.map Prod.fst).Nodup
  · rw [if_pos nd,if_pos (ids ▸ nd)]
    symm
    cases p with
    | rename f inv l _ =>
      have inj : Function.Injective f := fun _ _ eq => by simpa only [l] using congrArg inv eq
      apply transport inj (env := []) (sink := .pin 0)
      · intro e; rw [GroupedKeyedObservation.erase_rename]; exact Readback.mate_rename _ (fun h => inj h) _
      · intro n; rw [GroupedKeyedObservation.erase_rename]; exact Readback.label_rename _ (fun h => inj h) _
      · intro n; simp [record,Net.renameNodes,GroupedKeyedObservation.lookup_rename inj]
    | order ns ws =>
      apply root_eq
      · intro e; exact Readback.unique_perm (ws.symm.filterMap _)
      · intro n; exact Readback.unique_perm ((ns.map (fun v => (v.1,GroupedRequestMachine.eraseTag v.2))).symm.filterMap _)
      · intro n
        have lookup : h.nodes.lookup n = g.nodes.lookup n := by
          apply Option.ext
          intro a
          rw [GroupedKeyedObservation.lookup_spec (ids ▸ nd),GroupedKeyedObservation.lookup_spec nd]
          exact ns.symm.mem_iff
        simp [record,lookup]
    | flip x y rest eq =>
      apply root_eq (g := g) (h := ⟨g.nodes,(y,x)::rest⟩) (tag := fun _ => rfl) (records := fun _ => rfl)
      intro e
      by_cases hx : x = e <;> by_cases hy : y = e <;> simp_all [mate,erase,Net.mapLabels]
  · rw [if_neg nd,if_neg (fun m => nd (ids.symm ▸ m))]

def atFuel (g : Graph Node) (k : Nat) : Option Term :=
  Quot.lift (fun raw => rawAt raw k) (fun _ _ p => invariant p k) g

theorem representative (raw : Net Node) (ids : (raw.nodes.map Prod.fst).Nodup) (k : Nat) :
    atFuel (graphOf raw) k = read raw k [] (fun _ => []) (.pin 0) := if_pos ids

/-- Any two presentations of the same graph with unique node IDs give
    identical root reads, including failures, at each individual fuel. -/
theorem same_graph (same : graphOf g = graphOf h) (ids : (g.nodes.map Prod.fst).Nodup) (k : Nat) :
    read g k [] (fun _ => []) (.pin 0) = read h k [] (fun _ => []) (.pin 0) := by
  have names : (g.nodes.map Prod.fst).Nodup = (h.nodes.map Prod.fst).Nodup :=
    congrArg ReachableNodeIds.graphUnique same
  have also := names.mp ids
  rw [← representative g ids,← representative h also,same]

theorem monotone (hit : atFuel g k = some t) (more : k ≤ m) : atFuel g m = some t := by
  induction g using Quot.ind with
  | _ raw =>
    change rawAt raw k = some t at hit
    change rawAt raw m = some t
    unfold rawAt at hit ⊢
    split at hit <;> rename_i ids
    · simpa only [if_pos ids] using AmbientCopyRead.fuel_mono hit more
    · contradiction

def observation : Observer Record Empty := fun g t => ∃ k, atFuel g k = some t

theorem unique (first : observation g t) (second : observation g u) : t = u := by
  obtain ⟨k,a⟩ := first
  obtain ⟨m,b⟩ := second
  exact Option.some.inj ((monotone a (Nat.le_max_left k m)).symm.trans (monotone b (Nat.le_max_right k m)))

open FrontCopySoundnessTest (terminalNet source normalForm placement closed)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem terminal_read : atFuel (graphOf terminalNet) 80 = some normalForm :=
  (representative terminalNet (by decide +kernel) 80).trans AmbientCopyRead.terminal_read

/-- Every maximal physical order on this example reaches the same graph
    after 64 steps and its ambient observer denotes exactly the source NF. -/
theorem every_maximal (run : Schedule.MaximalRun (RunStep FrontCopyMachine.implementation)
    (start FrontCopyMachine.implementation placement source closed) out) :
    ∃ h, out = some (64,h) ∧ h.val = graphOf terminalNet ∧
      ∀ v, observation h.val v ↔ source.NormalFormOf v := by
  obtain ⟨h,result,eq,_⟩ := FrontCopySoundnessTest.every_physical_maximal run
  refine ⟨h,result,eq,fun v => ?_⟩
  rw [eq]
  have observed : observation (graphOf terminalNet) normalForm := ⟨80,terminal_read⟩
  have nf := FrontCopySoundnessTest.normalizes
  exact ⟨fun seen => unique observed seen ▸ nf,fun other => nf.unique other ▸ observed⟩

end S8S10.PortOrigin.AmbientCopyObservation
