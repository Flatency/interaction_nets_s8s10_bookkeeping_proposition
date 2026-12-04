import S8S10.ExtendedSourceMachine
import S8S10.ReplicaPublicExample

namespace S8S10.PortOrigin.ExtendedReplicaFrontier

open GroupedOperandExample (source closed pos neg)
open ReplicaPublicExample (atStep)
open ExtendedSourceMachine (Read Fires)
open FrontCopyFanHistory (compareRequests)
open SocketCausality (Tree atNode)

private abbrev seed := refInit allLAPP source
private abbrev proposal : ForkChildReference.Proposal :=
  ⟨ReplicaContactExample.parent,ReplicaContactExample.inner,[],ReferenceExamples.dupTerm⟩

private theorem root_site : GroupedForkRead.Located (atStep 10) 18 9 source proposal := by
  constructor
  · unfold HistoryOracle.LiveFan ActiveAt Net.HasWire; decide +kernel
  · decide +kernel
  · rfl
  · rfl
  · intro e mem; cases mem
  all_goals first | rfl | decide +kernel | intro i; cases i <;> decide +kernel

private theorem root_choice : SourceTableSemantics.Justifies Read source (atStep 10) 18 9 false := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 10 seed
  have read := GroupedForkRead.read_initial closed pre root_site
  exact ⟨[],_,Or.inl (Or.inr read),GroupedForkRead.select closed pre read⟩

private def operandState (operand : Bool) := atStep (if operand then 11 else 12)

private theorem operand_choice (s : Bool) : SourceTableSemantics.Justifies Read source
    (operandState s) (pos s) (neg s) true := by
  let r := operandState s
  let x := (atNode r (pos s) .dupPos).get (by cases s <;> decide +kernel)
  let y := (atNode r (neg s) .dupNeg).get (by cases s <;> decide +kernel)
  have named : GroupedOperandRead.NamedPorts r (pos s) (neg s) := by
    refine ⟨x,y,(Option.some_get _).symm,(Option.some_get _).symm,?_⟩
    intro i; cases s <;> cases i <;> decide +kernel
  have live : HistoryOracle.LiveFan r (pos s) (neg s) := by
    unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
    cases s <;> decide +kernel
  obtain ⟨rows,read⟩ := GroupedOperandRead.of_locate (t := source) (cut := []) live
    (by cases s <;> decide +kernel) named (by cases s <;> decide +kernel)
  exact ⟨[],rows,Or.inr read,GroupedOperandRead.select read⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
private theorem contacts : TraceSourceJoin.contacts [] (atStep 13).past.reverse =
    [⟨atStep 10,18,9,false⟩,⟨atStep 11,37,26,true⟩,⟨atStep 12,36,27,true⟩] := by rfl

/-- Strict reachability up to the replica. The three prior fan steps are
    individually justified by their grouped source tables. -/
theorem thirteen : Schedule.Trace (Fires source) (atStep 13).past.reverse seed (atStep 13) := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 13 seed
  obtain ⟨fs,tr,_⟩ := pre.labels
  have hist : (atStep 13).past = fs.reverse ++ [] := FixedReference.past_of_trace tr
  have native : Schedule.Trace (RefFire compareRequests) (atStep 13).past.reverse seed (atStep 13) := by
    simpa only [hist,List.append_nil,List.reverse_reverse] using tr
  apply SourceTableSemantics.realize native
  intro c mem
  change c ∈ TraceSourceJoin.contacts [] _ at mem
  rw [contacts] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact root_choice
  · exact operand_choice true
  · exact operand_choice false

private def isInput : Tree → Bool
  | .input _ => true
  | .output .. => false

/-- The COMM replica in the negative principal excludes the grouped
    compiler-fork rule as well as the two propagation-based operands. -/
theorem no_read (xs rows) : ¬ Read source (atStep 13) 22 35 xs rows := by
  have dyn : DynamicBinderMeeting.locate (atStep 13) 22 35 = none := by decide +kernel
  have fro : FrozenFanContact.locate (atStep 13) 22 35 = none := by decide +kernel
  have ident : GeneralIdentityBindings.locate (atStep 13) 22 35 = none := by decide +kernel
  have missing : ForkOperandReplay.locate (atStep 13) 22 35 = none := by decide +kernel
  have born : (atNode (atStep 13) 35 .dupNeg).map isInput = some false := by decide +kernel
  rintro ((⟨d,loc,_⟩ | grouped) | operand)
  · cases d <;> simp_all [SourceBindingAgreement.Located]
  · obtain ⟨m,loc,_⟩ := GroupedForkRead.value grouped
    simp [loc.negative,ForkChildReference.Fork.tree,isInput] at born
  · obtain ⟨_,cut,u,w,_⟩ := operand
    exact Option.noConfusion (w.located.symm.trans missing)

/-- Unbounded scripts cannot justify either choice for this reachable fan. -/
theorem not_covered : ¬ SourceTableReference.Covered Read allLAPP source := by
  intro covers
  obtain ⟨b,xs,rows,read,_⟩ := covers thirteen (ReplicaContactExample.exposure true).1
  exact no_read xs rows read

/-- The additional replica window obtains COMM from four distinct lexical wires. -/
theorem replica_choice :
    ReplicaWindow.query (atStep 13) 22 35 = some false ∧
    (∀ i j, ReplicaContactExample.table ReplicaContactExample.site.branch i j =
      some [ReplicaContactExample.binding i j]) ∧
    (∀ i j k l, ReplicaContactExample.binding i j = ReplicaContactExample.binding k l ↔ i = k ∧ j = l) :=
  ⟨by decide +kernel,ReplicaContactExample.bindings.1,ReplicaContactExample.bindings.2.2.2⟩

end S8S10.PortOrigin.ExtendedReplicaFrontier
