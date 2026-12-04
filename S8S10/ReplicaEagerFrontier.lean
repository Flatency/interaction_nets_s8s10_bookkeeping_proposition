import S8S10.ReplicaEagerMachine

namespace S8S10.PortOrigin.ReplicaEagerFrontier

open SocketCausality (Tree atNode)
open LastCopyEagerContact (frontier ids)
open ReplicaPublicExample (atStep)
open GroupedOperandExample (source closed)
open FrontCopyFanHistory (compareRequests)

private def isInput : Tree → Bool
  | .input _ => true
  | .output .. => false

/-- Producer-shape tests only. Their failure rules out source windows
    at every script length, including scripts that revisit a beta redex. -/
private def excluded (r : RefState) (p n : Nat) : Bool :=
  (DynamicBinderMeeting.locate r p n).isNone && (FrozenFanContact.locate r p n).isNone &&
  (GeneralIdentityBindings.locate r p n).isNone && (ForkOperandReplay.locate r p n).isNone &&
  (ReplicaContact.locate r p n).isNone && (ReplicaOperandContact.locate r p n).isNone &&
  ((atNode r n .dupNeg).map isInput == some false)

private theorem no_replica (off : excluded r p n = true) : ¬ ReplicaOperandMachine.Read t r p n xs rows := by
  simp only [excluded,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at off
  obtain ⟨⟨⟨⟨⟨⟨dynamic,frozen⟩,identity⟩,operand⟩,replica⟩,child⟩,born⟩ := off
  rintro ((((⟨d,loc,_⟩ | group) | old) | cross) | fresh)
  · cases d <;> simp_all [SourceBindingAgreement.Located]
  · obtain ⟨m,loc,_⟩ := GroupedForkRead.value group
    simp [loc.negative,ForkChildReference.Fork.tree,isInput] at born
  · obtain ⟨_,_,_,w,_⟩ := old
    exact Option.noConfusion (w.located.symm.trans operand)
  · obtain ⟨_,_,_,_,loc,_⟩ := cross
    exact Option.noConfusion (loc.symm.trans replica)
  · obtain ⟨_,_,_,_,_,loc,_⟩ := fresh
    exact Option.noConfusion (loc.symm.trans child)

set_option maxRecDepth 100000

/-- At both generations and both eager APP contacts, adding eager windows
    strictly increases coverage. The previous reader has no table at all. -/
theorem eager_gain (later : Bool) (c : LastCopyEagerContact.Contact) :
    let r := frontier later
    let (p,n) := ids later c
    (∀ xs rows, ¬ ReplicaOperandMachine.Read LastCopyCollision.source r p n xs rows) ∧
    ∃ table, ReplicaEagerMachine.Read LastCopyCollision.source r p n (LastCopyEagerContact.script later) table ∧
      BindingChoice.select table = some true := by
  dsimp only
  obtain ⟨table,read,_,pick⟩ := LastCopyEagerContact.windows later c
  refine ⟨fun _ _ => no_replica ?_,table,.inr read,pick⟩
  cases later <;> cases c <;> decide +kernel

abbrev stop := atStep 20

theorem before_gap : Schedule.Trace (ReplicaEagerMachine.Fires source) stop.past.reverse
    (refInit allLAPP source) stop :=
  ReplicaEagerMachine.replica_prefix ReplicaOperandStrictExample.twenty.1

theorem live : HistoryOracle.LiveFan stop 40 36 := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  decide +kernel

theorem no_window (xs rows) : ¬ ReplicaEagerMachine.Read source stop 40 36 xs rows := by
  have prior : excluded stop 40 36 = true := by decide +kernel
  have eager : LastCopyEagerContact.locate stop 40 36 = none := by decide +kernel
  rintro (old | ⟨_,_,_,found,_⟩)
  · exact no_replica prior old
  · exact Option.noConfusion (found.symm.trans eager)

/-- Even an unbounded search for a finite script cannot cover the next
    waiting pair of this closed program. Its first twenty steps are strict. -/
theorem uncovered : ¬ SourceTableReference.Covered ReplicaEagerMachine.Read allLAPP source := by
  intro covered
  obtain ⟨_,xs,rows,read,_⟩ := covered before_gap live
  exact no_window xs rows read

theorem checkpoint_gap (h m : Nat) (reached : 21 ≤ h) :
    ReplicaEagerMachine.search.checkpoint allLAPP source h m = false := by
  have pre := ((SourceTableSemantics.explained_iff ReplicaEagerMachine.compatible closed
    (.nil (s := refInit allLAPP source))).mp before_gap).1
  have len : stop.past.reverse.length = 20 := by decide +kernel
  exact ReplicaEagerMachine.search.reject_of_gap ReplicaEagerMachine.compatible closed pre live
    (fun ⟨xs,rows,read,_⟩ => no_window xs rows read) (by omega) m

end S8S10.PortOrigin.ReplicaEagerFrontier
