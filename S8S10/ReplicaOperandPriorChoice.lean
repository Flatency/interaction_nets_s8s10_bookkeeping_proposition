import S8S10.ReplicaSourceMachine
import S8S10.ReplicaOperandContact

namespace S8S10.PortOrigin.ReplicaOperandPriorChoice

open SocketCausality (Tree)

/-- The positive input tag of the interaction producing the negative fan.
    A fork already present in the compiler graph has no producer action. -/
private def producer : Tree → Option Tag
  | .input _ => none
  | .output a _ _ _ => some a.positive

private theorem fork_producer (der : DynamicBinderAncestry.Derives g tree l)
    (fork : l = .fork f) : producer tree = none ∨ producer tree = some .dupPos := by
  cases der <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl

private theorem not_dynamic (hit : ReplicaOperandContact.locate r p n = some s)
    (old : DynamicBinderMeeting.locate r p n = some d) : False := by
  obtain ⟨y,neg,der⟩ := (DynamicBinderMeeting.locate_iff.mp old).negative
  have eq := Option.some.inj (neg.symm.trans (ReplicaOperandContact.locate_iff.mp hit).2)
  have newTag : producer y = some .lapp := eq ▸ rfl
  rcases fork_producer der rfl with seed | comm <;> simp [newTag] at *

/-- Only a frozen, an identity, or an inherited operand window can overlap.
    The LAPP producer of this negative fan rules out a dynamic compiler
    fork, a grouped initial fork, and the earlier replica COMM window. -/
theorem select (hit : ReplicaOperandContact.locate r p n = some s)
    (old : ReplicaSourceMachine.Read t r p n xs rows) : BindingChoice.select rows = some true := by
  have neg := (ReplicaOperandContact.locate_iff.mp hit).2
  rcases old with (((⟨d,loc,w⟩ | group) | operand) | replica)
  · cases d with
    | frozen => exact w.select
    | identity => exact w.select
    | dynamic => exact (not_dynamic hit loc).elim
  · obtain ⟨m,loc,_⟩ := GroupedForkRead.value group
    cases Option.some.inj (neg.symm.trans loc.negative)
  · exact GroupedOperandRead.select operand
  · obtain ⟨_,_,_,_,loc,_⟩ := replica
    have eq := Option.some.inj (neg.symm.trans (ReplicaContact.locate_iff.mp loc).2)
    cases (Tree.output.inj eq).1

end S8S10.PortOrigin.ReplicaOperandPriorChoice
