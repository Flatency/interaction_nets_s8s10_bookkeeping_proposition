import S8S10.GroupedBoundaryRepair
import S8S10.ForkOperandCells

namespace S8S10.PortOrigin.GroupedFrontier

open SourceReadBoundary (blocked move)
open ForkChildWindow (state source)
open ForkChildSearch (afterChild)
open ForkOperandCells (Site before afterBeta)
open GroupedBoundaryRepair (seed stepAt actionAt child)
open GroupedSourceMachine (Fires Read)
open SocketCausality (atNode Tree)
open FrontCopyFanHistory (compareRequests)

private theorem next_state : stepAt state child = afterChild := by
  change _ = ReferenceDriver.tick compareRequests state
  have first : (First.moves state.net).head? = some child := by decide +kernel
  obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp
    (nativeRhs_total .dupPos .dupNeg rfl rfl (compareRequests state 33 9))
  simp [ReferenceDriver.tick,ReferenceDriver.next,first,stepAt,NativeCoverageTree.next,child,rule]

/-- This is the actual list used by the driver up to its first missing
    source rule, including both of the grouped COMM frames. -/
theorem eleven : Schedule.Trace (Fires source) afterChild.past.reverse seed afterChild ∧
    afterChild.past.length = 11 := by
  have cross := (GroupedBoundaryRepair.delayed_crossing (.nil (s := state)) (by simp)).2.2
  have run := GroupedBoundaryRepair.first_ten.append
    (.cons (next_state ▸ cross : Fires source state (actionAt state child) afterChild) .nil)
  have native := ((SourceTableSemantics.explained_iff GroupedSourceMachine.compatible ForkOperandCells.closed
    (.nil (s := seed))).mp run).1
  have hist : afterChild.past.reverse = blocked.past.reverse ++ [actionAt blocked move] ++ [actionAt state child] := by
    simp only [FixedReference.past_of_trace native,seed,refInit,List.append_nil,List.reverse_reverse]
  exact ⟨hist.symm ▸ run,ForkChildSearch.eleven.1⟩

/-- The driver would next choose the outer argument occurrence. There
    are also two independent operand fans and an ordinary LAM copy. -/
theorem enabled : First.moves afterChild.net =
    [⟨37,20,.dupPos,.dupNeg⟩,⟨36,26,.dupPos,.dupNeg⟩,⟨32,27,.dupPos,.dupNeg⟩,GroupedBoundaryRepair.copy] :=
  by decide +kernel

private def birthSlot (t : Tree) : Option (Tag × Tag × Nat) := match t with
  | .input _ => none
  | .output a i _ _ => some (a.positive,a.negative,i)

theorem shape (s : Site) :
    DynamicBinderMeeting.locate afterChild s.nodes.1 s.nodes.2 = none ∧
    FrozenFanContact.locate afterChild s.nodes.1 s.nodes.2 = none ∧
    GeneralIdentityBindings.locate afterChild s.nodes.1 s.nodes.2 = none ∧
    (atNode afterChild s.nodes.2 .dupNeg).bind birthSlot =
      some (.lapp,.dupNeg,if s = .head then 3 else 2) := by
  cases s <;> decide +kernel

/-- The new grouped rule needs an original negative compiler fork. Each
    waiting operand instead came from LAPP spread. This excludes every
    source script, even scripts deeper than the current native prefix. -/
theorem no_read (s : Site) (xs rows) : ¬ Read source afterChild s.nodes.1 s.nodes.2 xs rows := by
  obtain ⟨dynamic,frozen,identity,born⟩ := shape s
  rintro (⟨d,loc,_⟩ | grouped)
  · cases d <;> simp_all [SourceBindingAgreement.Located]
  · obtain ⟨m,loc,_⟩ := GroupedForkRead.value grouped
    simp only [loc.negative,Option.bind_some,ForkChildReference.Fork.tree,birthSlot] at born
    contradiction

/-- Reidentifying any of these contacts by its negative producer alone
    preserves the failure on every strict schedule. -/
theorem missing_by_producer (s : Site) (path : Schedule.Trace (Fires source) fs seed r)
    (live : HistoryOracle.LiveFan r p n)
    (known : atNode afterChild s.nodes.2 .dupNeg = some tree)
    (same : atNode r n .dupNeg = some tree) (xs rows) : ¬ Read source r p n xs rows := by
  have reach := ((SourceTableSemantics.explained_iff GroupedSourceMachine.compatible ForkOperandCells.closed
    (.nil (s := seed))).mp path).1.steps
  obtain ⟨_,donor⟩ := ForkOperandCells.reached
  obtain ⟨both,_⟩ := OnePrincipalCorrespondence.waiting (side := .neg) ForkOperandCells.closed
    reach donor live (ForkOperandCells.live s) same known
  exact fun read => no_read s xs rows (GroupedSourceMachine.compatible.transport ForkOperandCells.closed
    reach donor live (ForkOperandCells.live s) (both .pos) (both .neg) read)

/-- The first unavailable scheduled fan already has a source answer:
    the corresponding copy of T binds its own selected variable. The
    same diagonal explanation applies to the other two enabled operands. -/
theorem frontier (s : Site) :
    HistoryOracle.LiveFan afterChild s.nodes.1 s.nodes.2 ∧
    (∀ xs rows, ¬ Read source afterChild s.nodes.1 s.nodes.2 xs rows) ∧
    (∀ i j, PropagatedSocket.table afterChild before afterBeta s.nodes.1 s.nodes.2 i j =
      some (if i = j then [s.wire i] else [])) ∧
    ∀ b, PreservesBinding (BindingChoice.binding
      (PropagatedSocket.table afterChild before afterBeta s.nodes.1 s.nodes.2)) b ↔ b = true := by
  have good := ForkOperandCells.answer (o := compareRequests) s (.nil (s := afterChild)) (by simp)
  exact ⟨ForkOperandCells.live s,no_read s,good.1,good.2.1⟩

end S8S10.PortOrigin.GroupedFrontier
