import S8S10.ReplicaStrictExample
import S8S10.ReplicaOperandMachine

namespace S8S10.PortOrigin.ReplicaOperandStrictExample

open GroupedOperandExample (source closed)
open ReplicaPublicExample (atStep)
open ReplicaStrictExample (occurrence binder)
open FrontCopyFanHistory (compareRequests)
open SocketCausality (Tree atNode)

abbrev pos (operand : Bool) := if operand then 39 else 38
abbrev neg (operand : Bool) := if operand then 30 else 31
def move (operand : Bool) : Trace.Move := ⟨pos operand,neg operand,.dupPos,.dupNeg⟩

/-- Each operand observes one column of the preceding COMM. Its row
    chooses the variable copy and the same-address lambda copy. -/
def table (operand : Bool) : FanJointWitness.Cells := fun i j =>
  some (if i = j then [(occurrence i operand,binder i)] else [])

private def isInput : Tree → Bool
  | .input _ => true
  | .output .. => false

theorem no_prior_read (operand : Bool) (xs rows) :
    ¬ ReplicaSourceMachine.Read source (atStep 14) (pos operand) (neg operand) xs rows := by
  let r := atStep 14
  let p := pos operand
  let n := neg operand
  have dynamic : DynamicBinderMeeting.locate r p n = none := by cases operand <;> decide +kernel
  have frozen : FrozenFanContact.locate r p n = none := by cases operand <;> decide +kernel
  have identity : GeneralIdentityBindings.locate r p n = none := by cases operand <;> decide +kernel
  have other : ForkOperandReplay.locate r p n = none := by cases operand <;> decide +kernel
  have rep : ReplicaContact.locate r p n = none := by cases operand <;> decide +kernel
  have born : (atNode r n .dupNeg).map isInput = some false := by cases operand <;> decide +kernel
  change ¬ ReplicaSourceMachine.Read source r p n xs rows
  rintro (((⟨d,loc,_⟩ | group) | old) | cross)
  · cases d <;> simp_all [SourceBindingAgreement.Located]
  · obtain ⟨m,loc,_⟩ := GroupedForkRead.value group
    simp [loc.negative,ForkChildReference.Fork.tree,isInput] at born
  · obtain ⟨_,cut,u,w,_⟩ := old
    exact Option.noConfusion (w.located.symm.trans other)
  · obtain ⟨_,_,s,_,loc,_⟩ := cross
    exact Option.noConfusion (loc.symm.trans rep)

theorem live (s : Bool) : HistoryOracle.LiveFan (atStep 14) (pos s) (neg s) := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  cases s <;> decide +kernel

theorem six_not_covered : ¬ SourceTableReference.Covered ReplicaSourceMachine.Read allLAPP source := by
  intro cov
  obtain ⟨b,xs,rows,read,_⟩ := cov ReplicaStrictExample.fourteen (live true)
  exact no_prior_read true xs rows read

open ReplicaOperandMachine (Read Fires)
open Schedule (Trace)

private abbrev seed := refInit allLAPP source
private abbrev action (r : RefState) (s : Bool) := frameOf compareRequests r (pos s) (neg s) .dupPos .dupNeg
private abbrev fire (r : RefState) (s : Bool) := NativeCoverageTree.next compareRequests r (move s)

theorem report (s : Bool) : ReplicaOperandSourceTable.report (atStep 14) (pos s) (neg s) = some (table s) := by
  let rows := (ReplicaOperandSourceTable.report (atStep 14) (pos s) (neg s)).get (by cases s <;> decide +kernel)
  have same : rows = table s := by
    funext i j
    cases s <;> cases i <;> cases j <;> decide +kernel
  exact (Option.some_get _).symm.trans (congrArg some same)

private theorem fourteen_native : Trace (RefFire compareRequests) (atStep 14).past.reverse seed (atStep 14) :=
  ((SourceTableSemantics.explained_iff ReplicaSourceMachine.compatible closed (.nil (s := seed))).mp
    ReplicaStrictExample.fourteen).1

/-- A waiting operand keeps both diagonals and both empty off-diagonals
    through every finite delay that leaves its producer pair unconsumed. -/
theorem delayed_ann (s : Bool) (delay : Trace (Fires source) fs (atStep 14) r)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (pos s,neg s)) :
    Read source r (pos s) (neg s) [] (table s) ∧ (action r s).action.pairing = some true ∧
    Fires source r (action r s) (fire r s) ∧
    ∀ xs rows, Read source r (pos s) (neg s) xs rows → rows = table s := by
  obtain ⟨read,sel,_⟩ := ReplicaOperandMachine.at_operand (t := source) (by decide +kernel : (atStep 14).source? = some source) (report s)
  have initial := fourteen_native.steps
  have native := ((SourceTableSemantics.explained_iff ReplicaOperandMachine.compatible closed initial).mp delay).1
  have pre := (fourteen_native.append native).steps
  have first := live s
  obtain ⟨later,_,apart,_⟩ := PropagatedSocket.delay native skip (reference_compiled_wellFormed closed initial) first
  have px := SocketCausality.retained native first.2.1 (fun f mem => ⟨(apart f mem).1,(apart f mem).2.1⟩)
  have nx := SocketCausality.retained native first.2.2.1 (fun f mem => ⟨(apart f mem).2.2.1,(apart f mem).2.2.2⟩)
  have kept := ReplicaOperandMachine.compatible.transport closed initial pre first later px.symm nx.symm read
  have yes := ReplicaOperandMachine.compatible.agrees closed pre kept sel
  have label : (action r s).action.pairing = some true := by simpa [action,frameOf,actionOf] using yes
  have unique (xs rows) (other : Read source r (pos s) (neg s) xs rows) : rows = table s := by
    have back := ReplicaOperandMachine.compatible.transport closed pre initial later first px nx other
    rcases back with old | fresh
    · exact (no_prior_read s xs rows old).elim
    · have actual := (ReplicaOperandSourceTable.report_iff
        (t := source) (by decide +kernel : (atStep 14).source? = some source)).mpr ⟨xs,fresh⟩
      exact Option.some.inj (actual.symm.trans (report s))
  refine ⟨kept,label,SourceTableSemantics.of_justified (NativeCoverageTree.next_fire (m := move s)
    ((First.mem_moves ..).mpr later)) ?_,unique⟩
  intro b bit
  exact ⟨[],_,kept,sel.trans (congrArg some (Option.some.inj (label.symm.trans bit)))⟩

def afterFirst (s : Bool) := fire (atStep 14) s
def firstTwo (s : Bool) := [action (atStep 14) s,action (afterFirst s) (!s)]
def afterBoth (s : Bool) := fire (afterFirst s) (!s)

/-- The same two independently derived operand tables authorize both
    orders. The second table is transported along the first firing. -/
theorem both_orders (s : Bool) :
    Trace (Fires source) ((atStep 14).past.reverse ++ firstTwo s) seed (afterBoth s) := by
  have one := (delayed_ann s (.nil (s := atStep 14)) (by simp)).2.2.1
  have delay : Trace (Fires source) [action (atStep 14) s] (atStep 14) (afterFirst s) := .cons one .nil
  have skip : ∀ f ∈ [action (atStep 14) s], (f.positiveId,f.negativeId) ≠ (pos (!s),neg (!s)) := by
    intro f mem
    obtain rfl := List.mem_singleton.mp mem
    cases s <;> decide +kernel
  have two := (delayed_ann (!s) delay skip).2.2.1
  exact (ReplicaOperandMachine.prior_trace ReplicaStrictExample.fourteen).append (.cons one (.cons two .nil))

private theorem canonical_native : Trace (RefFire compareRequests) (atStep 20).past.reverse seed (atStep 20) := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 20 seed
  obtain ⟨fs,path,_⟩ := pre.labels
  have hist : (atStep 20).past = fs.reverse ++ [] := FixedReference.past_of_trace path
  simpa only [hist,List.append_nil,List.reverse_reverse] using path

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem twenty : Trace (Fires source) (atStep 20).past.reverse seed (atStep 20) ∧
    ReplicaOperandMachine.search.check 0 (atStep 20).past.reverse = true := by
  have check : ReplicaOperandMachine.search.check 0 (atStep 20).past.reverse = true := by decide +kernel
  exact ⟨(ReplicaOperandMachine.search.trace_iff ReplicaOperandMachine.compatible closed canonical_native).mpr
    ⟨0,check⟩,check⟩

private theorem take_path {R : α → β → α → Prop} (path : Trace R fs r u) (k : Nat) :
    ∃ v, Trace R (fs.take k) r v := by
  induction path generalizing k with
  | nil => exact ⟨_,by simp; exact .nil⟩
  | cons step _ ih =>
    cases k with
    | zero => exact ⟨_,.nil⟩
    | succ k =>
      obtain ⟨v,h⟩ := ih k
      exact ⟨v,.cons step h⟩

theorem every_prefix (k : Nat) : ∃ v,
    Trace (Fires source) ((atStep 20).past.reverse.take k) seed v := take_path twenty.1 k

def resumeFrom (s : Bool) := Nat.repeat (ReferenceDriver.tick compareRequests) 4 (afterBoth s)

private def suffix (s : Bool) := ((resumeFrom s).past.take 4).reverse

/-- Whichever operand fires first, the next four driver steps are ordinary.
    The strict path and every one of its twenty prefixes therefore exist
    in both orders, with each frame recording its own preceding graph. -/
theorem both_twenty (s : Bool) :
    Trace (Fires source) (resumeFrom s).past.reverse seed (resumeFrom s) ∧
    (resumeFrom s).past.length = 20 := by
  have sizes : (afterBoth s).past.length = 16 ∧ (resumeFrom s).past.length = 20 := by
    cases s <;> decide +kernel
  have none : (TraceSourceJoin.contacts (afterBoth s).past (suffix s)).isEmpty = true := by
    cases s <;> decide +kernel
  obtain ⟨_,path⟩ := ReferenceDriver.repeat_prefix compareRequests 4 (afterBoth s)
  obtain ⟨fs,run,_⟩ := path.labels
  have hist : (resumeFrom s).past = fs.reverse ++ (afterBoth s).past := FixedReference.past_of_trace run
  have size := congrArg List.length hist
  simp only [List.length_append,List.length_reverse,sizes.1,sizes.2] at size
  have len : fs.reverse.length = 4 := by simp only [List.length_reverse]; omega
  have names : suffix s = fs := by
    simp only [suffix,hist,List.take_append_of_le_length (Nat.le_of_eq len.symm),
      List.take_of_length_le (Nat.le_of_eq len),List.reverse_reverse]
  have strict : Trace (Fires source) fs (afterBoth s) (resumeFrom s) := by
    apply SourceTableSemantics.realize run
    intro c mem
    rw [← names,List.isEmpty_iff.mp none] at mem
    cases mem
  have done := (both_orders s).append strict
  have native := ((SourceTableSemantics.explained_iff ReplicaOperandMachine.compatible closed
    (.nil (s := seed))).mp done).1
  have labels := FixedReference.past_of_trace native
  exact ⟨by simpa only [labels,seed,refInit,List.append_nil,List.reverse_reverse] using done,sizes.2⟩

theorem both_prefixes (s : Bool) (k : Nat) : ∃ v,
    Trace (Fires source) ((resumeFrom s).past.reverse.take k) seed v := take_path (both_twenty s).1 k

end S8S10.PortOrigin.ReplicaOperandStrictExample
