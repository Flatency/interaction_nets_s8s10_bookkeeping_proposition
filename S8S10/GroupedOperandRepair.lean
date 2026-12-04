import S8S10.GroupedFrontier
import S8S10.ExtendedSourceMachine

namespace S8S10.PortOrigin.GroupedOperandRepair

open ForkChildWindow (source)
open ForkChildSearch (afterChild)
open ForkOperandCells (Site closed)
open FrontCopyFanHistory (compareRequests)
open GroupedBoundaryRepair (actionAt stepAt seed)
open ExtendedSourceMachine (Read Fires)
open GroupedOperandRead (exampleTable)
open Schedule (Trace Steps)

def move (s : Site) : PortOrigin.Trace.Move := ⟨s.nodes.1,s.nodes.2,.dupPos,.dupNeg⟩

private theorem nativePrefix : Trace (RefFire compareRequests) afterChild.past.reverse seed afterChild :=
  ((SourceTableSemantics.explained_iff GroupedSourceMachine.compatible closed (.nil (s := seed))).mp GroupedFrontier.eleven.1).1

/-- Any finite delay leaving an operand fan unfired preserves the exact
    variable/binder lists. The absence of the earlier readers is transported
    to the new state, so the table equality also covers their union. -/
theorem delayed_ann (s : Site) (delay : Trace (Fires source) fs afterChild r)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ s.nodes) :
    GroupedOperandRead.Read source r s.nodes.1 s.nodes.2 [] (exampleTable s) ∧
    (∀ ys rows, Read source r s.nodes.1 s.nodes.2 ys rows → rows = exampleTable s) ∧
    (actionAt r (move s)).action.pairing = some true ∧ Fires source r (actionAt r (move s)) (stepAt r (move s)) := by
  have path := ((SourceTableSemantics.explained_iff ExtendedSourceMachine.compatible closed nativePrefix.steps).mp delay).1
  have pre := (nativePrefix.append path).steps
  have first := ForkOperandCells.live s
  obtain ⟨live,_,apart,_⟩ := PropagatedSocket.delay path skip (reference_compiled_wellFormed closed nativePrefix.steps) first
  have pos := SocketCausality.retained path first.2.1 (fun f mem => ⟨(apart f mem).1,(apart f mem).2.1⟩)
  have neg := SocketCausality.retained path first.2.2.1 (fun f mem => ⟨(apart f mem).2.2.1,(apart f mem).2.2.2⟩)
  have read := GroupedOperandRead.transfer (GroupedOperandRead.example_read s)
    (RefState.initialNet_steps path.steps).symm live pos.symm neg.symm
  have all (ys rows) (reported : Read source r s.nodes.1 s.nodes.2 ys rows) : rows = exampleTable s := by
    rcases reported with other | operand
    · exact (GroupedFrontier.no_read s _ _ (GroupedSourceMachine.compatible.transport closed pre nativePrefix.steps
        live first pos neg other)).elim
    · exact GroupedOperandRead.agreement operand read
  have sel := GroupedOperandRead.select read
  have yes := GroupedOperandRead.agrees closed pre read sel
  have paired : (actionAt r (move s)).action.pairing = some true := by simpa [actionAt,move,frameOf,actionOf] using yes
  refine ⟨read,all,paired,ExtendedSourceMachine.of_operand (NativeCoverageTree.next_fire
    (m := move s) ((First.mem_moves ..).mpr live)) ?_⟩
  intro b bit
  have same : true = b := Option.some.inj (paired.symm.trans bit)
  exact ⟨[],_,read,sel.trans (congrArg some same)⟩

/-- The list of sites only chooses the next redex. Record the actual frame
    from the changing state at every step of this schedule. -/
def frames (r : RefState) : List Site → List Frame
  | [] => []
  | s :: ss => actionAt r (move s) :: frames (stepAt r (move s)) ss

def finish (r : RefState) : List Site → RefState
  | [] => r
  | s :: ss => finish (stepAt r (move s)) ss

private theorem sites_distinct {a b : Site} (apart : a ≠ b) : a.nodes ≠ b.nodes := by
  cases a <;> cases b <;> first | contradiction | decide

private theorem suffix (remaining : List Site) (nd : remaining.Nodup)
    (delay : Trace (Fires source) fs afterChild r)
    (skip : ∀ s ∈ remaining, ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ s.nodes) :
    Trace (Fires source) (frames r remaining) r (finish r remaining) ∧
    (frames r remaining).filterMap (fun f => f.action.pairing) = List.replicate remaining.length true := by
  induction remaining generalizing r fs with
  | nil => exact ⟨.nil,rfl⟩
  | cons s rest ih =>
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp nd
    obtain ⟨_,_,bit,ann⟩ := delayed_ann s delay (skip s List.mem_cons_self)
    have next := delay.append (.cons ann .nil)
    have avoid : ∀ y ∈ rest, ∀ f ∈ fs ++ [actionAt r (move s)], (f.positiveId,f.negativeId) ≠ y.nodes := by
      intro y mem f old
      rcases List.mem_append.mp old with before | last
      · exact skip y (.tail _ mem) f before
      · obtain rfl := List.mem_singleton.mp last
        exact sites_distinct (fun eq => absent (eq ▸ mem))
    obtain ⟨tail,paid⟩ := ih nodup next avoid
    exact ⟨.cons ann tail,by simp [frames,bit,paid,List.replicate_succ]⟩

/-- Any permutation, or just a sublist without repeats, is a valid strict
    continuation; each selected frame records a physical ANN. -/
theorem any_order (sites : List Site) (nd : sites.Nodup) :
    Trace (Fires source) (afterChild.past.reverse ++ frames afterChild sites) seed (finish afterChild sites) ∧
    (frames afterChild sites).filterMap (fun f => f.action.pairing) = List.replicate sites.length true := by
  obtain ⟨tail,paid⟩ := suffix sites nd (.nil (s := afterChild)) (by simp)
  exact ⟨(ExtendedSourceMachine.prior_trace GroupedFrontier.eleven.1).append tail,paid⟩

def canonical : List Site := [.argument,.innerArgument,.head]

private def orders : List (List Site) :=
  [[.argument,.innerArgument,.head],[.argument,.head,.innerArgument],
   [.innerArgument,.argument,.head],[.innerArgument,.head,.argument],
   [.head,.argument,.innerArgument],[.head,.innerArgument,.argument]]

private theorem in_orders (perm : sites.Perm canonical) : sites ∈ orders := by
  have len : sites.length = 3 := perm.length_eq
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c : Site, sites = [a,b,c] := by
    cases sites with | nil => simp at len | cons a tail =>
    cases tail with | nil => simp at len | cons b tail =>
    cases tail with | nil => simp at len | cons c tail =>
    have final : tail = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    exact ⟨_,_,_,by rw [final]⟩
  have nd := perm.nodup_iff.mpr (show canonical.Nodup by decide)
  cases a <;> cases b <;> cases c <;> simp_all [orders,List.nodup_cons]

private def decoded (sites : List Site) := FrontCopyReplay.decode (finish afterChild sites)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem same_tables : orders.all (fun sites => decide
    ((decoded sites).nodes.Perm (decoded canonical).nodes ∧ (decoded sites).wires.Perm (decoded canonical).wires)) = true :=
  by decide +kernel

/-- ANN allocates no replacement nodes. All six complete schedules even
    agree on local-key nodes and oriented wires up to table ordering. -/
theorem same_graph (perm : sites.Perm canonical) :
    graphOf (FrontCopyReplay.decode (finish afterChild sites)) = graphOf (FrontCopyReplay.decode (finish afterChild canonical)) := by
  have pair := of_decide_eq_true (List.all_eq_true.mp same_tables sites (in_orders perm))
  exact Quot.sound (.order pair.1 pair.2)

theorem readback (perm : sites.Perm canonical) (depth : Nat) :
    FrontCopyTerminal.atFuel (finish afterChild sites) depth =
    FrontCopyTerminal.atFuel (finish afterChild canonical) depth := by
  have sourcePath {xs : List Site} (nd : xs.Nodup) := (any_order xs nd).1
  have reached {xs : List Site} (nd : xs.Nodup) :=
    ((SourceTableSemantics.explained_iff ExtendedSourceMachine.compatible closed (.nil (s := seed))).mp (sourcePath nd)).1.steps
  have nd : canonical.Nodup := by decide
  rw [FrontCopyTerminal.finite_read closed (reached (perm.nodup_iff.mpr nd)),
    FrontCopyTerminal.finite_read closed (reached nd),same_graph perm]

end S8S10.PortOrigin.GroupedOperandRepair
