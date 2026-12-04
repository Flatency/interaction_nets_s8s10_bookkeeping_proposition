import S8S10.ExtendedSourceMachine
import S8S10.ReplicaContact

namespace S8S10.PortOrigin.ReplicaPriorChoice

open ReplicaContact (Site)
open SocketCausality (Tree)

private theorem not_frozen (rep : ReplicaContact.locate r p n = some s)
    (old : FrozenFanContact.locate r p n = some d) : False := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp old
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨y,neg,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b,born,_⟩ := Option.bind_eq_some_iff.mp rest
  have bad := (Option.some.inj ((ReplicaContact.locate_iff.mp rep).2.symm.trans neg)).trans
    (FrozenFanContact.births_exact born).2
  cases (Tree.output.inj bad).1

private theorem not_identity (rep : ReplicaContact.locate r p n = some s)
    (old : GeneralIdentityBindings.locate r p n = some d) : False := by
  obtain ⟨_,x,y,_,neg,_⟩ := GeneralIdentityBindings.locate_iff.mp old
  have bad := Option.some.inj ((ReplicaContact.locate_iff.mp rep).2.symm.trans neg)
  cases (Tree.output.inj bad).1

private theorem not_operand (rep : ReplicaContact.locate r p n = some s)
    (read : GroupedOperandRead.Read t r p n xs rows) : False := by
  obtain ⟨_,_,_,e,_⟩ := read
  obtain ⟨_,y,a,_,neg,_,got,_⟩ := OperandRequestHistory.anchor_origins (ForkOperandReplay.location e.located).1
  have shape := Option.some.inj (neg.symm.trans (ReplicaContact.locate_iff.mp rep).2)
  have absent : OperandRequestHistory.origin false s.negative = none := by
    cases h : s.branch <;> simp only [ReplicaContact.Site.negative,h] <;> rfl
  exact Option.noConfusion (got.symm.trans (shape ▸ absent))

/-- The negative producer is a COMM copy. It cannot be the LAPP
    output of a frozen contact, the LAM output of an identity contact,
    the inherited operand request, or an original compiler fork.
    A dynamic source table, if present, selects COMM. -/
theorem select (rep : ReplicaContact.locate r p n = some s)
    (read : ExtendedSourceMachine.Read t r p n xs rows) : BindingChoice.select rows = some false := by
  rcases read with ((⟨d,loc,w⟩ | group) | operand)
  · cases d with
    | dynamic => exact w.select
    | frozen => exact (not_frozen rep loc).elim
    | identity => exact (not_identity rep loc).elim
  · obtain ⟨m,loc,_⟩ := GroupedForkRead.value group
    cases Option.some.inj ((ReplicaContact.locate_iff.mp rep).2.symm.trans loc.negative)
  · exact (not_operand rep operand).elim

end S8S10.PortOrigin.ReplicaPriorChoice
