import S8S10.ReplicaCopiedForkWindow
import S8S10.SourceReachableReplay

namespace S8S10.PortOrigin.CopiedForkAgreement

open SocketCausality (Tree atNode feasible physical)
open DynamicBinderAncestry (lamOut commOut inputs)
open GroupedRequestOrigins (History Request Label)
open ReplicaCopiedForkWindow (Read ancestry)
open FrontCopyFanHistory (compareRequests)
open HistoryOracle (LiveFan)
open ProducerBindingTransport (key)
open Schedule (Steps)

def positive (s : ReplicaContact.Site) (b : Bool) : Tree :=
  let obj := Tree.input (.lambda s.object)
  lamOut 2 (lamOut b.toNat (lamOut s.branch.toNat obj s.parent.tree) s.child.tree)
    (commOut (!s.branch).toNat (lamOut 2 obj s.parent.tree) s.inner.tree)

theorem parents (hit : ancestry x y = some (s,b)) :
    x = positive s b ∧ y = commOut b.toNat s.positive s.negative := by
  unfold ancestry at hit
  split at hit <;> try contradiction
  rename_i a slot l n
  obtain ⟨z,parse,rest⟩ := Option.bind_eq_some_iff.mp hit
  have ⟨hl,hn⟩ := ReplicaContact.parse_iff.mp parse
  obtain ⟨_,test,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,check,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  simp only [guard] at test check
  split at test <;> try contradiction
  split at check <;> try contradiction
  obtain ⟨act,idx⟩ := Bool.and_eq_true_iff.mp (by assumption : (_ == _ && _ == _) = true)
  exact ⟨beq_iff_eq.mp (by assumption), by rw [beq_iff_eq.mp act,hl,hn]; exact congrArg (fun i => commOut i _ _) (beq_iff_eq.mp idx)⟩

/-- The opposite parent arm is disjoint from each arm of its child. A
    child arm contains a use, so those two lists cannot be equal. -/
private theorem different_groups (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (w : ReplicaWindow.Evidence r s m) (b : Bool) :
    GroupedRequestMachine.absoluteUses m.parent.origin (!s.branch) ≠
      GroupedRequestMachine.absoluteUses m.child.origin b := by
  have pv := CompiledForkCells.valid_lookup (ReplicaForkSearch.lookup_sound ct pre w.parent).1
  have cv := CompiledForkCells.valid_lookup (ReplicaForkSearch.lookup_sound ct pre w.child).1
  obtain ⟨_,owner,edge⟩ := ReplicaForkSearch.edge_sound ct pre w.parent w.child w.edge
  obtain ⟨u,mem⟩ := CompiledForkCells.populated cv b
  have inside : u ∈ CompilerForkPath.arm m.parent.origin s.branch := by
    rw [edge]; cases b <;> simp_all [CompilerForkPath.positions]
  intro equal
  simp only [ForkChainLabels.absolute_arm,owner] at equal
  have mapped := List.mem_map_of_mem (f := fun p => m.child.origin.owner ++ Branch.body :: p) mem
  obtain ⟨v,vOther,eq⟩ := List.mem_map.mp (equal ▸ mapped)
  have same : v = u := by simpa using eq
  subst v
  cases side : s.branch <;> simp [side] at inside vOther
  · exact pv.separate u inside vOther
  · exact pv.separate u vOther inside

theorem source_choice (read : Read t r p n xs rows) : BindingChoice.select rows = some false := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ran,total,rfl⟩ := read
  rw [ReplicaCopiedForkWindow.values ran total]
  apply BindingChoice.select_by_occupancy false (fun _ _ => rfl)
  intro i j
  simp [BindingChoice.binding,Patch.supports_comm]

/-- Both physical requests refer to the inner split. Their owners carry
    respectively the opposite parent group and the selected child group. -/
theorem native_choice (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (live : LiveFan r p n) (names : key r p n = some (x,y))
    (born : ancestry x y = some (s,b)) (located : ReplicaWindow.resolve r s = some m) :
    compareRequests r p n = false := by
  obtain ⟨rfl,rfl⟩ := parents born
  obtain ⟨px,ny⟩ := ProducerBindingTransport.key_iff.mp names
  have parts := inputs (SocketCausality.feasible_of_extract ny)
  have copy := inputs parts.1
  have obj := inputs copy.1
  have inner := (inputs parts.2).2
  have lam := SocketCausality.lambda_seed ct pre obj.1
  obtain ⟨parent,hp,_,gp,_⟩ := SocketCausality.fork_seed ct pre obj.2
  obtain ⟨child,hc,_,gc,_⟩ := SocketCausality.fork_seed ct pre copy.2
  obtain ⟨fork,hi,_,_⟩ := SocketCausality.fork_seed ct pre inner
  have w := ReplicaWindow.resolve_iff.mp located
  have diff : parent.uses.get (!s.branch) ≠ child.uses.get b := by
    have left := Option.some.inj ((gp (!s.branch)).symm.trans
      (ReplicaForkSearch.groups_of_lookup ct pre obj.2 w.parent (!s.branch)))
    have right := Option.some.inj ((gc b).symm.trans
      (ReplicaForkSearch.groups_of_lookup ct pre copy.2 w.child b))
    rw [left,right]; exact different_groups ct pre w b
  let moving := {fork with owner := parent.through (!s.branch) fork.owner}
  let copied := {fork with owner := child.through b (parent.through s.branch fork.owner)}
  have unequal : moving.owner ≠ copied.owner := fun eq => diff (History.copy.inj eq).2.1
  let object := child.through b (parent.through s.branch (.source s.object))
  have pos : FrontCopyReplay.records r p .dupPos = some (.front moving (some (object,.binder))) := by
    rw [SocketCausality.records px]
    simp only [positive,lamOut,commOut,physical,ReplicaContact.ForkName.tree,moving,object] at lam hp hc hi ⊢
    cases s.branch <;> cases b <;> rw [lam,hp,hc,hi] <;> rfl
  have neg : FrontCopyReplay.records r n .dupNeg = some (.fork copied) := by
    rw [SocketCausality.records ny]
    simp only [ReplicaContact.Site.positive,ReplicaContact.Site.negative,lamOut,commOut,physical,
      ReplicaContact.ForkName.tree,copied] at lam hp hc hi ⊢
    cases s.branch <;> cases b <;> rw [lam,hp,hc,hi] <;> rfl
  rw [FrontCopyFanHistory.compare_eq ct pre live]
  simp [FrontCopyReplay.oracle,GroupedRequestOrigins.decision,pos,neg,Label.request,unequal]

theorem compatible : SourceTableSemantics.Compatible Read where
  agrees ct pre read picked := by
    have choice := Option.some.inj ((source_choice read).symm.trans picked)
    obtain ⟨live,_,_,_,_,_,_,_,key,born,loc,_⟩ := read
    exact (native_choice ct pre live key born loc).trans choice
  named _ _ read _ := by
    obtain ⟨_,_,_,_,_,_,_,_,key,_⟩ := read
    exact Option.isSome_iff_exists.mpr ⟨_,key⟩
  transport _ left right _ live pos neg read := by
    obtain ⟨_,x,y,s,b,m,d,u,names,born,loc,rest⟩ := read
    obtain ⟨fs,l,_⟩ := left.labels
    obtain ⟨gs,h,_⟩ := right.labels
    have same := (ReplicaWindow.resolve_retained (s := s) h).trans (ReplicaWindow.resolve_retained l).symm
    exact ⟨live,x,y,s,b,m,d,u,by simpa only [key,pos,neg] using names,born,same.trans loc,rest⟩

theorem union_compatible : SourceTableSemantics.Compatible ReplicaCopiedForkWindow.WithCopied :=
  ReplicaEagerMachine.compatible.union compatible

/-- From a successful source window, construct the actual COMM at these
    principals and compare the two root observations along every finite
    physical continuation without another fan meeting. -/
theorem crossing (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (window : Read t r p n xs rows) :
    NestedSpreadReplay.Crosses r p n false
      (SourcePrefixReplay.completeWith (SourceTableReference.answer ReplicaCopiedForkWindow.WithCopied)) := by
  have pick := source_choice window
  have native := compatible.agrees ct pre window pick
  have src := (SourceTableReference.reachable_answer union_compatible ct pre).mpr
    ⟨xs,rows,Or.inr window,pick⟩
  exact NestedSpreadReplay.cross_of_answer ct pre window.1 native
    (fun _ => by simp [SourcePrefixReplay.completeWith,src])

/-- Either principal suffices across schedules. The entire table,
    including variable marks, agrees for any independently exposing script. -/
theorem bindings (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (other : Steps (RefStep compareRequests) j (refInit A t) u)
    (left : Read t r p n xs rows) (live : LiveFan u a b)
    (first : OnePrincipalCorrespondence.fanPrincipal pol r p n = some tree)
    (second : OnePrincipalCorrespondence.fanPrincipal pol u a b = some tree) :
    Read t u a b xs rows ∧ ∀ ys table, Read t u a b ys table → rows = table := by
  obtain ⟨both,_⟩ := OnePrincipalCorrespondence.waiting ct pre other left.1 live first second
  have moved := compatible.transport ct pre other left.1 live (both .pos) (both .neg) left
  exact ⟨moved,fun _ _ read => ReplicaCopiedForkWindow.same_table moved read⟩

private instance (r : RefState) (p n : Nat) : Decidable (LiveFan r p n) := by
  unfold LiveFan ActiveAt Net.HasWire
  infer_instance

private def locate (r : RefState) (p n : Nat) : Option (Term × DynamicBinderContact.Description) := do
  guard (decide (LiveFan r p n))
  let (x,y) ← key r p n
  let (s,b) ← ancestry x y
  let m ← ReplicaWindow.resolve r s
  return (m.src,← ReplicaCopiedForkWindow.description s m b)

private theorem read_iff : Read t r p n xs rows ↔
    ∃ d u, locate r p n = some (t,d) ∧ FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some u ∧
      (∀ i j, (d.cell u i j).isSome = true) ∧ rows = d.cell u := by
  constructor
  · rintro ⟨live,x,y,s,b,m,d,u,names,born,loc,src,desc,run,total,eq⟩
    exact ⟨d,u,by simp [locate,guard,live,names,born,loc,src,desc],run,total,eq⟩
  · rintro ⟨d,u,loc,run,total,eq⟩
    obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp loc
    obtain ⟨⟨x,y⟩,names,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨s,b⟩,born,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨m,data,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨v,desc,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj rest
    have live : LiveFan r p n := by
      by_cases hit : LiveFan r p n
      · exact hit
      · simp [guard,hit,failure] at ok
    exact ⟨live,x,y,s,b,m,_,u,names,born,data,rfl,desc,run,total,eq⟩

private def lookup (budget : Nat) (r : RefState) (p n : Nat) : Option Bool := do
  let (t,d) ← locate r p n
  let xs ← FiniteSourceHistory.findScript (fun u => (BindingChoice.select (d.cell u)).isSome) budget
    (FiniteSourceHistory.initial t)
  let u ← FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs
  BindingChoice.select (d.cell u)

def search : SourceTableSearch.Search Read where
  lookup := lookup
  exact_iff := by
    intro A t k r p n bit budget ct pre
    constructor
    · intro found
      obtain ⟨⟨t',d⟩,loc,rest⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨xs,script,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨u,run,pick⟩ := Option.bind_eq_some_iff.mp rest
      have read := read_iff.mpr ⟨d,u,loc,run,((BindingChoice.select_eq_some_iff ..).mp pick).1,rfl⟩
      obtain ⟨_,_,_,_,_,_,_,_,_,_,resolved,src,_⟩ := read
      have term := Option.some.inj ((ReplicaWindow.resolve_iff.mp resolved).source.symm.trans (RefState.source_of_steps ct pre))
      obtain rfl := src.symm.trans term
      exact ⟨xs,_,(FiniteSourceHistory.findScript_sound script).1,
        read_iff.mpr ⟨d,u,loc,run,((BindingChoice.select_eq_some_iff ..).mp pick).1,rfl⟩,pick⟩
    · rintro ⟨xs,rows,len,read,pick⟩
      have eq := (source_choice read).symm.trans pick
      obtain ⟨d,u,loc,run,_,rfl⟩ := read_iff.mp read
      obtain ⟨ys,found⟩ := Option.isSome_iff_exists.mp (FiniteSourceHistory.findScript_complete
        (test := fun u => (BindingChoice.select (d.cell u)).isSome) len run (Option.isSome_iff_exists.mpr ⟨_,pick⟩))
      obtain ⟨_,v,ran,hit⟩ := FiniteSourceHistory.findScript_sound found
      obtain ⟨b,sel⟩ := Option.isSome_iff_exists.mp hit
      have again := read_iff.mpr ⟨d,v,loc,ran,((BindingChoice.select_eq_some_iff ..).mp sel).1,rfl⟩
      simpa [lookup,loc,found,ran] using (source_choice again).trans eq

def unionSearch : SourceTableSearch.Search ReplicaCopiedForkWindow.WithCopied :=
  ReplicaEagerMachine.search.union search ReplicaEagerMachine.compatible compatible

open ReplicaEagerFrontier (stop)
open GroupedOperandExample (source closed)

set_option maxRecDepth 100000 in
/-- The twenty-first fan pair needs one source beta before the window's
    own checked contraction. This is the exact budget for the whole union. -/
theorem budget (m : Nat) : unionSearch.lookup m stop 40 36 = if m = 0 then none else some false := by
  have pre := ((SourceTableSemantics.explained_iff ReplicaEagerMachine.compatible closed
    (.nil (s := refInit allLAPP source))).mp ReplicaEagerFrontier.before_gap).1.steps
  have first : search.lookup 1 stop 40 36 = some false := by decide +kernel
  obtain ⟨xs,rows,len,read,pick⟩ := (search.exact_iff closed pre).mp first
  cases m with
  | zero =>
    have missing : search.lookup 0 stop 40 36 = none := by decide +kernel
    cases hit : unionSearch.lookup 0 stop 40 36 with
    | none => rfl
    | some b =>
      obtain ⟨ys,other,l,prior | fresh,sel⟩ := (unionSearch.exact_iff closed pre).mp hit
      · exact (ReplicaEagerFrontier.no_window ys other prior).elim
      · have ans := (search.exact_iff closed pre).mpr ⟨ys,other,l,fresh,sel⟩
        exact Option.noConfusion (missing.symm.trans ans)
  | succ n =>
    exact (unionSearch.exact_iff closed pre).mpr ⟨xs,rows,by omega,Or.inr read,pick⟩

theorem public_twenty_one : ∃ f, (∀ fallback,
    Schedule.Trace (RefFire (SourcePrefixReplay.completeWith
      (SourceTableReference.answer ReplicaCopiedForkWindow.WithCopied) fallback)) (stop.past.reverse ++ [f])
      (refInit allLAPP source) (ReplicaPublicExample.atStep 21)) ∧
      f.positiveId = 40 ∧ f.negativeId = 36 ∧ f.action.pairing = some false := by
  obtain ⟨f,strict,p,n,choice⟩ := ReplicaCopiedForkWindow.twenty_one
  exact ⟨f,(SourceReachableReplay.every_completion union_compatible closed .nil).mp strict,
    p,n,choice.trans ReplicaCopiedForkWindow.choose⟩

end S8S10.PortOrigin.CopiedForkAgreement
