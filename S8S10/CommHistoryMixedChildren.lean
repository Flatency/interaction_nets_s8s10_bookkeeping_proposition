import S8S10.CommHistoryCompatibility
import S8S10.GroupedResidualCertificate
import S8S10.SparseForkSeparation
import S8S10.LambdaCopyPortBindings

namespace S8S10.PortOrigin.CommHistoryMixedChildren
open Source (Addr)
open GroupedSelfLive (src script)
open GroupedSelfBlocked (stop p n)
open CommHistoryCompatibility (mixedKey confirmed)
open OmegaCommHistories (base reports)
open GroupedResidualSource (rowTicket colTicket)
open CompletePortLamping (table)
open CommRowSourceHistory (rowIndex columnIndex)

set_option maxRecDepth 100000

private def liftKey (k : ProducerBindingTransport.Key) : Option CompleteMeetingKeys.Key := do
  let g := GroupedSelfLive.start.net
  let mk := ProducerOmegaPeriod.completeTree (SourcePlacementRecovery.fromGraph g) src g
  return (← mk k.1,← mk k.2)

private theorem lift_actual {r : RefState} {i j : Nat}
    (pre : Schedule.Steps (RefStep o) l GroupedSelfConsequences.seed r)
    (full : CompleteMeetingKeys.key src r i j = some nm)
    (raw : ProducerBindingTransport.key r i j = some legacy) : liftKey legacy = some nm := by
  obtain ⟨a,b⟩ := CompleteMeetingKeys.key_iff.mp full
  obtain ⟨x,y⟩ := ProducerBindingTransport.key_iff.mp raw
  have left := ProducerOmegaPeriod.reconstruct a x
  have right := ProducerOmegaPeriod.reconstruct b y
  rw [SourcePlacementRecovery.placement,RefState.initialNet_of_steps pre] at left right
  exact Option.bind_eq_some_iff.mpr ⟨_,left,Option.bind_eq_some_iff.mpr ⟨_,right,rfl⟩⟩

private theorem full_of_old {r : RefState} {i j : Nat}
    (pre : Schedule.Steps (RefStep o) l GroupedSelfConsequences.seed r) (live : HistoryOracle.LiveFan r i j)
    (raw : ProducerBindingTransport.key r i j = some legacy) (named : liftKey legacy = some nm) :
    CompleteMeetingKeys.key src r i j = some nm := by
  obtain ⟨k,full⟩ := CompleteMeetingKeys.total GroupedSelfLive.closed pre live
  exact Option.some.inj ((lift_actual pre full raw).symm.trans named) ▸ full

/-- Complete native names reconstructed from the two actual source-named producer trees. -/
def childKey (b : Bool) : CompleteMeetingKeys.Key :=
  (liftKey (GroupedResidualPins.sourceTree b)).get (by cases b <;> decide +kernel)

private theorem child_code (b : Bool) : liftKey (GroupedSelfBlocked.pair b) = some (childKey b) := by
  rw [GroupedResidualPins.tree_at_pair]
  exact (Option.some_get _).symm

theorem name (b : Bool) : CompleteMeetingKeys.key src stop (p b) (n b) = some (childKey b) := by
  obtain ⟨_,native⟩ := FiniteNativeReplay.fixed GroupedSelfBlocked.path
  exact full_of_old native.steps (GroupedSelfBlocked.live b) (GroupedSelfBlocked.named b) (child_code b)

private theorem root_code : liftKey GroupedSelfLive.pair = some mixedKey :=
  lift_actual (GroupedSelfLive.reached (fun _ _ _ => false)) CommHistoryCompatibility.mixed_key GroupedSelfLive.named

private theorem child_shape (b : Bool) :
    (childKey b).1 = CommPortBindings.column mixedKey.1 mixedKey.2 b ∧ rowIndex (childKey b).2 = none ∧
    CommPortHistories.leaf (childKey b).2 := by
  cases b <;> refine ⟨by decide +kernel,by decide +kernel,?_⟩ <;> change actionOf .lam .dupNeg false ≠ CommPortBindings.comm <;> decide
private theorem root_shape : rowIndex mixedKey.2 = none ∧ columnIndex mixedKey.1 = none ∧
    CommPortHistories.leaf mixedKey.1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  change actionOf .lam .dupNeg false ≠ CommPortBindings.comm
  decide

private theorem row_tickets :
    ProducerShellPorts.fromTree src GroupedSelfLive.start.net true mixedKey.1 = some ⟨rowTicket false,rowTicket true⟩ := by decide +kernel
private theorem body_tickets (b : Bool) :
    ProducerShellPorts.fromTree src GroupedSelfLive.start.net false (childKey b).2 = some ⟨colTicket b false,colTicket b true⟩ := by
  cases b <;> decide +kernel

private theorem grouped_accepts (ok : LambdaSocketRows.accepts t req m = true) :
    GroupedLambdaSockets.accepts t req m = true := by
  obtain ⟨original,forks⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨original,List.all_eq_true.mpr (fun u mem => ?_)⟩
  have hit := List.all_eq_true.mp forks u mem
  cases found : Source.binderAt t u with
  | none => simp [LambdaSocketRows.fork,found] at hit
  | some owner =>
    have shape := hit
    simp only [LambdaSocketRows.fork,found,bind,Option.bind] at shape
    split at shape
    · rw [GroupedLambdaSockets.binary found (by assumption)]
      exact hit
    · contradiction

private theorem clash (b i j : Bool) (ne : i ≠ j) :
    SparseForkSeparation.clash src (rowTicket i) (colTicket b j) = true := by
  cases b <;> cases i <;> cases j <;> first | contradiction | decide +kernel

private theorem base_shell (leaf : CommPortHistories.leaf tree)
    (named : ProducerShellPorts.fromTree t net pol tree = some q) (i : Bool) :
    base t net pol tree xs s i = ProducerShellPorts.arm t s pol (q.get i) := by
  have old : ProducerPortFamilies.map t net pol tree xs s i = ProducerShellPorts.arm t s pol (q.get i) := by
    change (if (ProducerShellPorts.fromTree t net pol tree).isSome || (!pol && (ProducerForkPorts.request t net tree).isSome)
        then _ else _) = _
    rw [named]
    simp only [Option.isSome_some,Bool.true_or,if_true,ProducerForkPorts.shell_arm named,ProducerShellPorts.map,named]
    rfl
  cases tree with
  | input n => exact old
  | output act slot p n => exact (congrFun (CommPortBindings.other _ leaf) i).trans old

private theorem binding_witness (edge : BindingChoice.binding (table s (CompletePortLamping.lexical s) q) i j) :
    ∃ l r v a, q.positive i = some l ∧ q.negative j = some r ∧ l v a = true ∧ r v a = true ∧
      Source.binderAt s.erase v = some a := by
  obtain ⟨ws,cell,full⟩ := (Option.any_eq_true ..).mp edge
  obtain ⟨item,mem⟩ := List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using full)
  obtain ⟨l,hl,rest⟩ := Option.bind_eq_some_iff.mp cell
  obtain ⟨r,hr,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨v,a,_,_,accepted⟩ := CompletePortLamping.mem_entries.mp mem
  exact ⟨l,r,v,a,hl,hr,accepted⟩

private theorem mark_here (sub : RepeatedLocalHistory.subtree s q = some (.lam m body)) :
    RepeatedSource.markAt s q = some m := by
  simpa using (DynamicBinderPorts.under sub []).trans (show RepeatedSource.markAt (.lam m body) [] = some m from rfl)

/-- A binding in a child cross cell would put two lambda shells on one lexical
    path. The native tickets require different exclusive uses of the same
    source fork. Prefix-comparable shell paths preserve all earlier uses. -/
theorem no_off_diagonal (b : Bool) :
    ¬ BindingReportSupport.OffDiagonal (reports src GroupedSelfLive.start.net (childKey b)) := by
  rintro ⟨xs,w,⟨s,q,decoded,rows⟩,i,j,ne,edge⟩
  have geo := child_shape b
  have en : childKey b = (CommPortBindings.column mixedKey.1 mixedKey.2 b,(childKey b).2) := Prod.ext geo.1 rfl
  rw [en] at decoded
  obtain ⟨old,prior,_,rfl⟩ := (CommRowSourceHistory.column_iff geo.2.1).mp decoded
  obtain ⟨ran,rfl⟩ := (CommRowSourceHistory.base_iff root_shape.1 root_shape.2.1).mp prior
  have lexical : CompletePortLamping.transported src xs s = CompletePortLamping.lexical s :=
    funext fun _ => funext fun _ => propext (AddressWireTransport.input GroupedSelfLive.closed ran)
  rw [← rows,lexical] at edge
  obtain ⟨left,right,v,a,join_,neg,leftYes,rightYes,bound⟩ := binding_witness edge
  obtain ⟨row,rowRead,rest⟩ := Option.bind_eq_some_iff.mp join_
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  change base src GroupedSelfLive.start.net true mixedKey.1 xs s i = some row at rowRead
  change base src GroupedSelfLive.start.net false (childKey b).2 xs s j = some right at neg
  rw [base_shell root_shape.2.2 row_tickets] at rowRead
  rw [base_shell geo.2.2 (body_tickets b)] at neg
  have rowTicketAt : (Branches.mk (rowTicket false) (rowTicket true)).get i = rowTicket i := by cases i <;> rfl
  have colTicketAt : (Branches.mk (colTicket b false) (colTicket b true)).get j = colTicket b j := by cases j <;> rfl
  rw [rowTicketAt] at rowRead
  rw [colTicketAt] at neg
  obtain ⟨_,⟨m,_,mr,mp⟩,rfl⟩ := (LambdaCopyPortBindings.arm_scope src s (rowTicket i) true v a).mp
    ⟨row,rowRead,(Bool.and_eq_true_iff.mp leftYes).1⟩
  obtain ⟨q,⟨n,_,nr,np⟩,inside⟩ := (LambdaCopyPortBindings.arm_scope src s (colTicket b j) false v a).mp
    ⟨right,neg,rightYes⟩
  have rowAbove : a <+: v := by
    obtain ⟨_,tail,rfl,_,_⟩ := LexicalSubterm.binder_iff.mp bound
    exact List.prefix_append ..
  have colAbove : q <+: v := (List.prefix_append q [.body]).trans (List.isPrefixOf_iff_prefix.mp inside)
  exact (SparseForkSeparation.clash_iff.mp (clash b i j ne))
    (SparseForkSeparation.comparable ran (mark_here mr) (mark_here nr)
      (grouped_accepts mp) (grouped_accepts np) rowAbove colAbove)

def profile (w : FanJointWitness.Cells) :=
  ([false,true].flatMap fun i => [false,true].map fun j => (w i j).map List.length, BindingChoice.select w)

theorem diagonal (b : Bool) :
    (CommHistorySearch.tables base src GroupedSelfLive.start.net (childKey b) (script false)).map profile =
      [([some 1,some 0,some 0,some 1],some true)] := by cases b <;> decide +kernel

theorem confirmed_child (b d : Bool) :
    CompleteKeyDecisions.Selects (confirmed reports) src GroupedSelfLive.start.net (childKey b) d ↔ d = true := by
  have mem : ([some 1,some 0,some 0,some 1],some true) ∈
      (CommHistorySearch.tables base src GroupedSelfLive.start.net (childKey b) (script false)).map profile := by
    rw [diagonal]; simp
  obtain ⟨w,inTables,profileEq⟩ := List.mem_map.mp mem
  have yes : CompleteKeyDecisions.Selects reports src GroupedSelfLive.start.net (childKey b) true :=
    ⟨script false,w,(CommHistorySearch.mem_tables GroupedSelfLive.closed).mp inTables,congrArg Prod.snd profileEq⟩
  have good := BindingReportSupport.ann_iff.mpr ⟨yes,no_off_diagonal b⟩
  exact ⟨fun h => BindingReportSupport.unique h good,fun e => e ▸ good⟩

abbrev reader := CompleteKeyReference.reader (confirmed reports)

theorem at_child (b d : Bool) : SourceTableSemantics.Justifies reader src stop (p b) (n b) d ↔ d = true := by
  obtain ⟨_,native⟩ := FiniteNativeReplay.fixed GroupedSelfBlocked.path
  rw [CompleteKeyDecisions.at_key (name b),RefState.initialNet_of_steps native.steps]
  exact confirmed_child b d

/-- Both awaiting child pairs are simultaneously live after 31 confirmed steps. -/
theorem simultaneous :
    Schedule.Steps (Schedule.Unlabelled (SourceTableSemantics.Fires reader src)) 31 GroupedSelfConsequences.seed stop ∧
      ∀ b, HistoryOracle.LiveFan stop (p b) (n b) ∧
        ∀ d, SourceTableSemantics.Justifies reader src stop (p b) (n b) d ↔ d = true :=
  ⟨GroupedSelfBlocked.distinct_lengths.1 ▸
    (GroupedSelfBlocked.path_if reader ((CommHistoryCompatibility.mixed_confirmed false).mpr rfl)).steps,
   fun b => ⟨GroupedSelfBlocked.live b,at_child b⟩⟩

private theorem at_root (d : Bool) :
    CompleteKeyDecisions.Selects (confirmed reports) src GroupedSelfLive.start.net mixedKey d ↔ d = false := by
  have yes := CommHistoryCompatibility.mixed_confirmed d
  rw [CompleteKeyDecisions.at_key CommHistoryCompatibility.mixed_key,
    RefState.initialNet_of_steps (GroupedSelfLive.reached (fun _ _ _ => false))] at yes
  exact yes

/-- The original 37-step certificate names its three actual contacts. Resolving
    its producer leaves recovers the complete keys at those same contacts. -/
theorem trace : Schedule.Trace (SourceTableSemantics.Fires reader src) (GroupedSelfConsequences.frames false)
    GroupedSelfConsequences.seed (GroupedSelfConsequences.last false) := by
  obtain ⟨_,native⟩ := FiniteNativeReplay.raw_iff.mp GroupedResidualCertificate.raw
  apply SourceTableSemantics.realize native
  intro c mem
  change c ∈ TraceSourceJoin.contacts [] (GroupedSelfConsequences.frames false) at mem
  obtain ⟨_,prior⟩ := TraceSourceJoin.reached (seed := GroupedSelfConsequences.seed) .nil native c mem
  have live := (TraceContactCommit.realized native c mem).1
  have found := List.mem_map_of_mem (f := GroupedResidualCertificate.entry) mem
  rw [GroupedResidualCertificate.entries] at found
  simp only [GroupedResidualCertificate.entry,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at found
  rcases found with ⟨old,bit⟩ | ⟨old,bit⟩ | ⟨old,bit⟩
  · apply (CompleteKeyDecisions.at_key (full_of_old prior live old root_code)).mpr
    rw [RefState.initialNet_of_steps prior]
    exact (at_root c.answer).mpr bit
  · apply (CompleteKeyDecisions.at_key (full_of_old prior live old (child_code false))).mpr
    rw [RefState.initialNet_of_steps prior]
    exact (confirmed_child false c.answer).mpr bit
  · apply (CompleteKeyDecisions.at_key (full_of_old prior live old (child_code true))).mpr
    rw [RefState.initialNet_of_steps prior]
    exact (confirmed_child true c.answer).mpr bit

/-- All maximal native interleavings for this placement halt after 37
    interactions. Their full terminal graphs have the same root readback. -/
theorem maximal (path : Schedule.MaximalRun (Schedule.Unlabelled (SourceTableSemantics.Fires reader src))
    GroupedSelfConsequences.seed out) :
    ∃ z, out = some (37,z) ∧ Readback.graphRoot? (graphOf z.net) = some GroupedSelfLive.nf ∧
      ∀ v, ResidualRequestReadback.observation.denotes z v ↔ v = GroupedSelfLive.nf := by
  have consistent : SourceTraceDecisions.Consistent (confirmed reports) src GroupedSelfLive.start.net :=
    fun a b => BindingReportSupport.unique a b
  have checked := SourceTraceDecisions.checks_of_consistent consistent trace
  obtain ⟨_,native⟩ := FiniteNativeReplay.raw_iff.mp GroupedResidualCertificate.raw
  have fixed := SourceTraceDecisions.replay GroupedSelfLive.closed native checked
  obtain ⟨z,fin,_,graph⟩ := CompleteKeyTraceCoverage.schedules
    (pick := CompleteKeyDecisions.choose (confirmed reports) src GroupedSelfLive.start.net)
    GroupedSelfLive.closed fixed (GroupedSelfConsequences.terminal false) checked path
  have atRoot := (congrArg Readback.graphRoot? graph).trans GroupedSelfConsequences.comm_native.2.2.2.2
  refine ⟨z,GroupedSelfConsequences.comm_native.2.1 ▸ fin,atRoot,fun v => ?_⟩
  change RetainedRoot.atRoot (graphOf z.net) _ v ↔ v = GroupedSelfLive.nf
  simp [RetainedRoot.atRoot,atRoot,eq_comm]

end S8S10.PortOrigin.CommHistoryMixedChildren
