import S8S10.OperandRequestHistory

namespace S8S10.PortOrigin.ReplicaContact

open Source (Addr)
open SocketCausality (Tree atNode feasible physical)
open DynamicBinderAncestry (lamOut commOut inputs)
open GroupedRequestOrigins (Request History route)
open GroupedRequestMachine (Record)

structure ForkName where
  owner : Addr
  divider : Addr
  deriving DecidableEq, Repr

def ForkName.tree (f : ForkName) : Tree := .input (.fork f.owner f.divider)

structure Site where
  object : Addr
  parent : ForkName
  child : ForkName
  inner : ForkName
  branch : Bool
  deriving DecidableEq, Repr

def Site.positive (s : Site) : Tree :=
  lamOut 2 (lamOut s.branch.toNat (.input (.lambda s.object)) s.parent.tree) s.child.tree

def Site.negative (s : Site) : Tree :=
  commOut s.branch.toNat (lamOut 2 (.input (.lambda s.object)) s.parent.tree) s.inner.tree

/-- In both patches the replica principal connects to the chosen auxiliary
    of the moving fan. The lambda and the copied fork name the same branch. -/
theorem routes (b : Bool) :
    ((nativeRhs false .lam .dupNeg).bind fun rhs => route rhs false .lam b.toNat) = some (.copy b) ∧
    ((nativeRhs false .dupPos .dupNeg).bind fun rhs => route rhs true .dupNeg b.toNat) = some (.copy b) := by
  cases b <;> decide

/-- Propose the lexical leaves and copy slot. Matching both whole trees
    validates the generating actions, the shared parents, and each slot. -/
private def propose : Tree → Tree → Option Site
  | .output _ _ (.output _ slot (.input (.lambda obj)) (.input (.fork par div))) (.input (.fork sub split)),
    .output _ _ _ (.input (.fork inner pivot)) =>
      some ⟨obj,⟨par,div⟩,⟨sub,split⟩,⟨inner,pivot⟩,slot == 1⟩
  | _,_ => none

def parse (x y : Tree) : Option Site := do
  let s ← propose x y
  guard (x == s.positive && y == s.negative)
  return s

theorem parse_iff : parse x y = some s ↔ x = s.positive ∧ y = s.negative := by
  constructor
  · intro hit
    obtain ⟨z,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,test,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    simpa [guard,failure] using test
  · rintro ⟨rfl,rfl⟩
    have found : propose s.positive s.negative = some s := by
      obtain ⟨_,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,b⟩ := s
      cases b <;> rfl
    simp [parse,found,guard]

def locate (r : RefState) (p n : Nat) : Option Site := do
  parse (← atNode r p .dupPos) (← atNode r n .dupNeg)

theorem locate_iff : locate r p n = some s ↔
    atNode r p .dupPos = some s.positive ∧ atNode r n .dupNeg = some s.negative := by
  constructor
  · intro hit
    obtain ⟨x,hx,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨y,hy,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨rfl,rfl⟩ := parse_iff.mp hit
    exact ⟨hx,hy⟩
  · rintro ⟨x,y⟩
    simpa only [locate,x,y,Option.bind_eq_bind,Option.bind_some] using
      (parse_iff.mpr ⟨rfl,rfl⟩ : parse s.positive s.negative = some s)

theorem retained (path : Schedule.Trace (RefFire o) fs r u)
    (live : HistoryOracle.LiveFan r p n) (away : ∀ f ∈ fs, DisjointPair f.positiveId f.negativeId p n) :
    locate u p n = locate r p n := by
  have pos := SocketCausality.retained path live.2.1 (fun f hf => ⟨(away f hf).1,(away f hf).2.1⟩)
  have neg := SocketCausality.retained path live.2.2.1 (fun f hf => ⟨(away f hf).2.2.1,(away f hf).2.2.2⟩)
  simp only [locate,pos,neg]

theorem seeds (h : locate r p n = some s) :
    feasible r.initialNet (.input (.lambda s.object)) .lam = true ∧
    feasible r.initialNet s.parent.tree .dupNeg = true ∧
    feasible r.initialNet s.child.tree .dupNeg = true ∧
    feasible r.initialNet s.inner.tree .dupNeg = true := by
  obtain ⟨x,y⟩ := locate_iff.mp h
  obtain ⟨obj,child⟩ := inputs (SocketCausality.feasible_of_extract x)
  obtain ⟨lam,parent⟩ := inputs obj
  exact ⟨lam,parent,child,(inputs (SocketCausality.feasible_of_extract y)).2⟩

/-- Evaluate the actual two producer trees on reachable compiled seeds.
    The negative replica retains the inner partition, with the selected
    outer use group recorded in its owner's history. -/
theorem records (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some s) :
    ∃ parent child inner : Request,
      parent.owner = .source s.parent.owner ∧ child.owner = .source s.child.owner ∧
      inner.owner = .source s.inner.owner ∧
      FrontCopyReplay.records r p .dupPos =
        some (.front child (some (parent.through s.branch (.source s.object),.binder))) ∧
      FrontCopyReplay.records r n .dupNeg =
        some (.fork {inner with owner := parent.through s.branch inner.owner}) := by
  obtain ⟨x,y⟩ := locate_iff.mp hit
  obtain ⟨hl,hp,hc,hi⟩ := seeds hit
  have l := SocketCausality.lambda_seed ct pre hl
  obtain ⟨parent,pr,po,_⟩ := SocketCausality.fork_seed ct pre hp
  obtain ⟨child,cr,co,_⟩ := SocketCausality.fork_seed ct pre hc
  obtain ⟨inner,ir,io,_⟩ := SocketCausality.fork_seed ct pre hi
  refine ⟨parent,child,inner,po,co,io,?_,?_⟩
  · rw [SocketCausality.records x]
    simp only [Site.positive,lamOut,physical,ForkName.tree] at *
    cases s.branch <;> rw [l,pr,cr] <;> rfl
  · rw [SocketCausality.records y]
    simp only [Site.negative,commOut,lamOut,physical,ForkName.tree] at *
    cases s.branch <;> rw [l,pr,ir] <;> rfl

theorem physical (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) (hit : locate r p n = some s) :
    FrontCopyFanHistory.compareRequests r p n = false := by
  obtain ⟨parent,child,inner,_,owner,_,pos,neg⟩ := records ct pre hit
  rw [FrontCopyFanHistory.compare_eq ct pre live]
  simp [FrontCopyReplay.oracle,GroupedRequestOrigins.decision,pos,neg,
    GroupedRequestOrigins.Label.request,owner,Request.through]

end S8S10.PortOrigin.ReplicaContact
