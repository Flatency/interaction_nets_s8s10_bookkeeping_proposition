import S8S10.ReplicaContact

namespace S8S10.PortOrigin.ReplicaOperandContact

open SocketCausality (Tree atNode feasible physical groups)
open DynamicBinderAncestry (lamOut commOut lappOut inputs)
open Source (Addr)
open GroupedRequestOrigins (Label)
open GroupedRequestMachine (Record)

structure Site where
  crossing : ReplicaContact.Site
  column : Bool
  application : Addr
  argument : Bool
  deriving DecidableEq, Repr

def Site.variable (s : Site) : Addr := s.application ++ [if s.argument then .arg else .fn]

def Site.positive (s : Site) : Tree :=
  commOut (2+s.column.toNat) s.crossing.positive s.crossing.negative

def Site.negative (s : Site) : Tree :=
  let c := s.crossing
  let obj : Tree := .input (.lambda c.object)
  let body := lamOut 3 obj c.parent.tree
  let app := lappOut c.branch.toNat (.input (.application s.application)) body
  let copied := lamOut c.branch.toNat obj c.parent.tree
  lappOut (if s.argument then 2 else 3) app (lamOut 3 copied c.child.tree)

/-- The preceding COMM restricts the inner-fork column. The opposing LAPP
    independently selects either its argument or its function occurrence. -/
theorem routes (col arg : Bool) :
    PropagatedSocket.frontLayout (actionOf .dupPos .dupNeg false) (2+col.toNat) =
      some (true,col.toNat,⟨false,true⟩) ∧
    PropagatedSocket.frontLayout (actionOf .lapp .dupNeg false) (if arg then 2 else 3) =
      some (false,(!arg).toNat,⟨false,true⟩) := by
  cases col <;> cases arg <;> decide

/-- Read the new COMM's two parents and the enclosing copied application.
    Full tree equality checks the LAPP copy and both inherited lambda
    outputs even when other interactions have intervened. -/
private def propose : Tree → Tree → Option Site
  | .output _ col x y, .output _ slot (.output _ _ (.input (.application obj)) _) _ => do
    return ⟨← ReplicaContact.parse x y,col == 3,obj,slot == 2⟩
  | _,_ => none

def parse (x y : Tree) : Option Site := do
  let s ← propose x y
  guard (x == s.positive && y == s.negative)
  return s

theorem parse_iff : parse x y = some s ↔ x = s.positive ∧ y = s.negative := by
  constructor
  · intro hit
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,test,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    simpa [guard,failure] using test
  · rintro ⟨rfl,rfl⟩
    have found := (ReplicaContact.parse_iff.mpr ⟨rfl,rfl⟩ :
      ReplicaContact.parse s.crossing.positive s.crossing.negative = some s.crossing)
    have hp : propose s.positive s.negative = some s := by
      obtain ⟨c,col,app,arg⟩ := s
      cases col <;> cases arg <;> simp [Site.positive,Site.negative,lappOut,commOut,propose,found]
    simp [parse,hp,guard]

def locate (r : RefState) (p n : Nat) : Option Site := do
  parse (← atNode r p .dupPos) (← atNode r n .dupNeg)

theorem locate_iff : locate r p n = some s ↔
    atNode r p .dupPos = some s.positive ∧ atNode r n .dupNeg = some s.negative := by
  constructor
  · intro hit
    obtain ⟨_,x,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,y,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨rfl,rfl⟩ := parse_iff.mp hit
    exact ⟨x,y⟩
  · rintro ⟨x,y⟩
    simpa only [locate,x,y,Option.bind_eq_bind,Option.bind_some] using
      (parse_iff.mpr ⟨rfl,rfl⟩ : parse s.positive s.negative = some s)

theorem retained (path : Schedule.Trace (RefFire o) fs r u)
    (live : HistoryOracle.LiveFan r p n) (away : ∀ f ∈ fs, DisjointPair f.positiveId f.negativeId p n) :
    locate u p n = locate r p n := by
  have pos := SocketCausality.retained path live.2.1 (fun f hf => ⟨(away f hf).1,(away f hf).2.1⟩)
  have neg := SocketCausality.retained path live.2.2.1 (fun f hf => ⟨(away f hf).2.2.1,(away f hf).2.2.2⟩)
  simp only [locate,pos,neg]

theorem seeds (hit : locate r p n = some s) :
    feasible r.initialNet (.input (.lambda s.crossing.object)) .lam = true ∧
    feasible r.initialNet s.crossing.parent.tree .dupNeg = true ∧
    feasible r.initialNet s.crossing.child.tree .dupNeg = true ∧
    feasible r.initialNet s.crossing.inner.tree .dupNeg = true := by
  obtain ⟨x,_⟩ := locate_iff.mp hit
  obtain ⟨pos,neg⟩ := inputs (SocketCausality.feasible_of_extract x)
  obtain ⟨obj,child⟩ := inputs pos
  obtain ⟨lam,parent⟩ := inputs obj
  exact ⟨lam,parent,child,(inputs neg).2⟩

/-- Along both halves of these producer histories each auxiliary names
    the corresponding source arm of the same compiler child. -/
theorem groups_at (s : Site) (g : Net Tag) (b : Bool) :
    groups g s.positive b = groups g s.crossing.child.tree b ∧
    groups g s.negative b = groups g s.crossing.child.tree b := by
  obtain ⟨c,col,app,arg⟩ := s
  cases col <;> cases arg <;> cases b <;> exact ⟨rfl,rfl⟩

theorem physical (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) (hit : locate r p n = some s) :
    FrontCopyFanHistory.compareRequests r p n = true := by
  obtain ⟨x,y⟩ := locate_iff.mp hit
  obtain ⟨hl,hp,hc,_⟩ := seeds hit
  have l := SocketCausality.lambda_seed ct pre hl
  obtain ⟨parent,pr,_⟩ := SocketCausality.fork_seed ct pre hp
  obtain ⟨child,cr,_⟩ := SocketCausality.fork_seed ct pre hc
  let g := r.initialNet
  let seed := FrontCopySeed.seed r
  have pos : (SocketCausality.physical g seed s.positive).bind Label.request = some child := by
    have h := ForkChildWindow.request_along g seed s.crossing.positive [(s.column,s.crossing.negative)]
    change (SocketCausality.physical g seed s.positive).bind Label.request = _ at h
    rw [h]
    simp only [ReplicaContact.Site.positive,lamOut,SocketCausality.physical,ReplicaContact.ForkName.tree,g,seed] at *
    cases s.crossing.branch <;> rw [l,pr,cr] <;> rfl
  have neg : (SocketCausality.physical g seed s.negative).bind Label.request = some child := by
    let mv := lamOut 3 (lamOut s.crossing.branch.toNat (.input (.lambda s.crossing.object)) s.crossing.parent.tree)
      s.crossing.child.tree
    have middle : SocketCausality.physical g seed mv = some (.front child
        (some (parent.through s.crossing.branch (.source s.crossing.object),.body))) := by
      simp only [mv,lamOut,SocketCausality.physical,ReplicaContact.ForkName.tree,g,seed] at *
      cases s.crossing.branch <;> rw [l,pr,cr] <;> rfl
    let app := lappOut s.crossing.branch.toNat (.input (.application s.application))
      (lamOut 3 (.input (.lambda s.crossing.object)) s.crossing.parent.tree)
    change (SocketCausality.physical g seed (lappOut (if s.argument then 2 else 3) app mv)).bind Label.request = _
    simp only [lappOut,SocketCausality.physical,middle]
    generalize SocketCausality.physical g seed app = rec
    cases s.argument <;> rfl
  rw [FrontCopyFanHistory.compare_eq ct pre live]
  simp only [FrontCopyReplay.oracle,GroupedRequestOrigins.decision,SocketCausality.records x,
    SocketCausality.records y]
  change (do let a ← (SocketCausality.physical g seed s.positive).bind Label.request
             let b ← (SocketCausality.physical g seed s.negative).bind Label.request
             pure (a.owner == b.owner && a.cut == b.cut) : Option Bool).getD false = true
  simp [pos,neg]

end S8S10.PortOrigin.ReplicaOperandContact
