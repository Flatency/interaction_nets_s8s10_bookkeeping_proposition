import S8S10.ReplicaEagerFrontier

namespace S8S10.PortOrigin.ReplicaCopiedForkWindow

open DynamicBinderAncestry (lamOut commOut)
open SocketCausality (Tree atNode)
open CompilerForkPath (arm)
open GroupedOperandExample (source closed)
open ReplicaEagerFrontier (stop)
open Development (Mark)
open RepeatedSource (markAt)

/-- The negative fan is a copied inner fork born at the earlier replica
    crossing. It names both parents. Check the positive fan independently:
    its lambda comes from the selected child arm and its copying request
    comes from the other arm of the parent fork. -/
def ancestry (x y : Tree) : Option (ReplicaContact.Site × Bool) := do
  let .output a slot l n := y | none
  let s ← ReplicaContact.parse l n
  let branch := slot == 1
  guard (a == actionOf .dupPos .dupNeg false && slot == branch.toNat)
  let obj := Tree.input (.lambda s.object)
  let copied := lamOut branch.toNat (lamOut s.branch.toNat obj s.parent.tree) s.child.tree
  let other := commOut (!s.branch).toNat (lamOut 2 obj s.parent.tree) s.inner.tree
  guard (x == lamOut 2 copied other)
  return (s,branch)

private def single : List α → Option α
  | [a] => some a
  | _ => none

/-- Look up the binder and its two variables in the actual outer beta
    successor. Each variable must lexically resolve to the candidate binder. -/
private def forkAt (s : ReplicaContact.Site) (m : ReplicaWindow.Data) (use : Source.Addr) :
    Option DynamicBinderPorts.Fork := do
  let owner := ReplicaBinding.binder (ReplicaWindow.cut s) (ReplicaWindow.owner s) use
  let read (i : Bool) := do
    let v := owner ++ .body :: (← single (arm m.inner.origin i))
    guard (Source.binderAt m.afterBeta.erase v == some owner)
    markAt m.afterBeta v
  return ⟨← markAt m.afterBeta owner,⟨← read false,← read true⟩⟩

def description (s : ReplicaContact.Site) (m : ReplicaWindow.Data) (branch : Bool) :
    Option DynamicBinderContact.Description := do
  let rows ← forkAt s m (← single (arm m.parent.origin (!s.branch)))
  let cols ← forkAt s m (← single (arm m.child.origin branch))
  return ⟨cols.owner,rows,cols⟩

/-- The second marked beta is discovered from the two dynamic owners.
    Each cell runs it and fetches the actual variable and its de Bruijn
    binder. No choice at the current encounter enters this computation. -/
def report (r : RefState) (p n : Nat) : Option FanJointWitness.Cells := do
  let (x,y) ← ProducerBindingTransport.key r p n
  let (s,branch) ← ancestry x y
  let m ← ReplicaWindow.resolve r s
  return (← description s m branch).cell m.afterBeta

private def firstUse : Source.Addr := [.fn,.body,.fn,.fn]
private def oldUse (i : Bool) : Mark := ⟨[.arg,.body] ++ ReplicaContactExample.innerUse i,[firstUse]⟩
def wire (i j : Bool) : Mark × Mark :=
  (Lineage.inserted (oldUse i) (ReplicaStrictExample.occurrence false j),
   Lineage.inserted (oldUse i) (ReplicaStrictExample.binder false))

def table : FanJointWitness.Cells := fun i j => some [wire i j]

set_option maxRecDepth 100000

theorem observed : report stop 40 36 = some table := by
  let q := (report stop 40 36).get (by decide +kernel)
  have cells : q = table := by
    funext i j
    cases i <;> cases j <;> decide +kernel
  exact (Option.some_get _).symm.trans (congrArg some cells)

theorem choose : BindingChoice.select table = some false := by
  apply BindingChoice.select_by_occupancy false
  · intro i j; rfl
  · intro i j; simp [table,BindingChoice.binding,Patch.supports_comm]

theorem distinct : (wire false false).2.origin = (wire true false).2.origin ∧
    (wire false false).2 ≠ (wire true false).2 ∧
    ∀ i j k l, wire i j = wire k l ↔ i = k ∧ j = l := by
  refine ⟨rfl,by decide,?_⟩
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l <;> decide

/-- Lift the concrete source table along either one of the producing
    principals, without using the other principal, the physical node names
    on the second schedule, or a supplied pairing decision. -/
theorem across (pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) k (refInit allLAPP source) r)
    (live : HistoryOracle.LiveFan r p n)
    (first : OnePrincipalCorrespondence.fanPrincipal pol stop 40 36 = some tree)
    (next : OnePrincipalCorrespondence.fanPrincipal pol r p n = some tree) :
    report r p n = some table ∧
      (∀ b, PreservesBinding (BindingChoice.binding table) b ↔ b = false) := by
  have path := ((SourceTableSemantics.explained_iff ReplicaEagerMachine.compatible closed
    (.nil (s := refInit allLAPP source))).mp ReplicaEagerFrontier.before_gap).1
  obtain ⟨both,_⟩ := OnePrincipalCorrespondence.waiting closed path.steps pre ReplicaEagerFrontier.live live first next
  obtain ⟨fs,native,_⟩ := pre.labels
  have resolve (s : ReplicaContact.Site) : ReplicaWindow.resolve r s = ReplicaWindow.resolve stop s :=
    (ReplicaWindow.resolve_retained native).trans (ReplicaWindow.resolve_retained path).symm
  have eq : report stop 40 36 = report r p n := by
    have pos : atNode stop 40 .dupPos = atNode r p .dupPos := both .pos
    have neg : atNode stop 36 .dupNeg = atNode r n .dupNeg := both .neg
    simp only [report,ProducerBindingTransport.key,pos,neg,← resolve]
  exact ⟨eq.symm.trans observed,((BindingChoice.select_eq_some_iff ..).mp choose).2⟩

/-- Other finite source scripts may expose the same two dynamic owners.
    The native history fixes the descriptors; all four cells are read in
    the supplied script's actual marked successor. -/
def Read : SourceTableSemantics.Reader := fun t r p n xs rows =>
  HistoryOracle.LiveFan r p n ∧ ∃ x y site b m d u, ProducerBindingTransport.key r p n = some (x,y) ∧
    ancestry x y = some (site,b) ∧ ReplicaWindow.resolve r site = some m ∧ m.src = t ∧
    description site m b = some d ∧ FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some u ∧
    (∀ i j, (d.cell u i j).isSome = true) ∧ rows = d.cell u

theorem of_report (src : r.source? = some t) (live : HistoryOracle.LiveFan r p n) (seen : report r p n = some rows)
    (total : ∀ i j, (rows i j).isSome = true) : ∃ xs, Read t r p n xs rows := by
  obtain ⟨⟨x,y⟩,key,hit⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨⟨s,b⟩,born,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨m,loc,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨d,desc,eq⟩ := Option.bind_eq_some_iff.mp hit
  cases Option.some.inj eq
  have window := ReplicaWindow.resolve_iff.mp loc
  cases Option.some.inj (window.source.symm.trans src)
  refine ⟨[ReplicaWindow.cut s],live,x,y,s,b,m,d,m.afterBeta,key,born,loc,rfl,desc,?_,total,rfl⟩
  simp [FiniteSourceHistory.run,window.beta]

theorem values {d : DynamicBinderContact.Description}
    (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some u)
    (total : ∀ i j, (d.cell u i j).isSome = true) :
    d.cell u = fun i j => some [DynamicBinderContact.ports d.target d.rows d.cols i j] := by
  funext i j
  obtain ⟨ws,h⟩ := Option.isSome_iff_exists.mp (total i j)
  unfold DynamicBinderContact.Description.cell at h
  obtain ⟨c,_,hit⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z,step,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨w,read,eq⟩ := Option.bind_eq_some_iff.mp hit
  have marks := ((DynamicBinderContact.wire_iff (FiniteSourceHistory.reach_of_run legal) c step).mp read).1
  exact h.trans (by simp only [← Option.some.inj eq,marks])

theorem same_table (one : Read t r p n xs left) (two : Read t r p n ys right) : left = right := by
  obtain ⟨_,x,y,s,b,m,d,u,key,born,loc,_,desc,ran,all,rfl⟩ := one
  obtain ⟨_,x',y',s',b',m',d',u',key',born',loc',_,desc',ran',all',rfl⟩ := two
  cases Option.some.inj (key.symm.trans key')
  cases Option.some.inj (born.symm.trans born')
  cases Option.some.inj (loc.symm.trans loc')
  cases Option.some.inj (desc.symm.trans desc')
  exact (values ran all).trans (values ran' all').symm

abbrev WithCopied := SourceTableSemantics.union ReplicaEagerMachine.Read Read

theorem bindings_across (pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) k (refInit allLAPP source) r)
    (live : HistoryOracle.LiveFan r p n)
    (first : OnePrincipalCorrespondence.fanPrincipal pol stop 40 36 = some tree)
    (next : OnePrincipalCorrespondence.fanPrincipal pol r p n = some tree) :
    (∃ xs, Read source r p n xs table) ∧ ∀ ys other, Read source r p n ys other →
      other = table ∧ (∀ b, PreservesBinding (BindingChoice.binding other) b ↔ b = false) := by
  obtain ⟨seen,only⟩ := across pre live first next
  obtain ⟨xs,read⟩ := of_report (RefState.source_of_steps closed pre) live seen (fun _ _ => rfl)
  refine ⟨⟨xs,read⟩,fun _ _ other => ?_⟩
  obtain rfl := same_table other read
  exact ⟨rfl,only⟩

set_option maxHeartbeats 4000000 in
/-- Strictly cross the former gap. The frame is the actual twenty-first
    native interaction, accepted with a source witness for all four wires. -/
theorem twenty_one : ∃ f, Schedule.Trace (SourceTableSemantics.Fires WithCopied source)
    (stop.past.reverse ++ [f]) (refInit allLAPP source) (ReplicaPublicExample.atStep 21) ∧
    f.positiveId = 40 ∧ f.negativeId = 36 ∧ f.action.pairing = BindingChoice.select table := by
  let f := frameOf FrontCopyFanHistory.compareRequests stop 40 36 .dupPos .dupNeg
  let mv : Trace.Move := ⟨40,36,.dupPos,.dupNeg⟩
  have target : NativeCoverageTree.next FrontCopyFanHistory.compareRequests stop mv = ReplicaPublicExample.atStep 21 := by
    change _ = ReferenceDriver.tick FrontCopyFanHistory.compareRequests stop
    have first : (First.moves stop.net).head? = some mv := by decide +kernel
    obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp
      (nativeRhs_total .dupPos .dupNeg rfl rfl (FrontCopyFanHistory.compareRequests stop 40 36))
    simp [ReferenceDriver.tick,ReferenceDriver.next,first,NativeCoverageTree.next,mv,rule]
  have step : RefFire FrontCopyFanHistory.compareRequests stop f (ReplicaPublicExample.atStep 21) :=
    target ▸ NativeCoverageTree.next_fire (m := mv) ((First.mem_moves ..).mpr ReplicaEagerFrontier.live)
  have pre := SourceTableSemantics.mono_trace (P := ReplicaEagerMachine.Read) (Q := WithCopied)
    Or.inl ReplicaEagerFrontier.before_gap
  have bit : f.action.pairing = some false := by decide +kernel
  have src : stop.source? = some source := by decide +kernel
  obtain ⟨xs,read⟩ := of_report src ReplicaEagerFrontier.live observed (fun _ _ => rfl)
  refine ⟨f,pre.append (.cons (SourceTableSemantics.of_justified step ?_) .nil),rfl,rfl,bit.trans choose.symm⟩
  intro d picked
  exact ⟨xs,table,.inr read,choose.trans (bit.symm.trans picked)⟩

end S8S10.PortOrigin.ReplicaCopiedForkWindow
