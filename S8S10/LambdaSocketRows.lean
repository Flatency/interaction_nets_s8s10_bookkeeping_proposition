import S8S10.CheckpointReportWords
import S8S10.OpenCopyCoordinates

namespace S8S10.PortOrigin.LambdaSocketRows

open Source (Addr binderAt usesOf)
open Development (Mark Marked)
open FiniteSourceHistory (addresses initial run)
open RepeatedLocalHistory (subtree)
open VariablePortReference (owner Ports observe?)
open SourceMarkWords (code)

/-- A native lambda socket supplies its original lambda and its required use sites.
    The source binder determines the opposite use at each binary fork. -/
def fork (t : Term) (use : Addr) (trail : List Addr) : Bool := (do
  let b ← binderAt t use
  let [l,r] := usesOf t b | none
  return (use == l && l ∈ trail && !(r ∈ trail)) || (use == r && r ∈ trail && !(l ∈ trail))).getD false

def accepts (t : Term) (ticket m : Mark) :=
  ticket.origin == m.origin && ticket.copies.all (fun use => fork t use m.copies)

structure Sockets where
  positive : Branches Mark
  negative : Branches Mark
  deriving DecidableEq, Repr

def shells (s : Marked) (t : Term) (ticket : Mark) (under : Addr) : List (Addr × Mark × Marked) :=
  (addresses s).filterMap fun a => do
    guard (under.isPrefixOf a)
    let .lam m b ← subtree s a | none
    guard (accepts t ticket m)
    return (a,m,b)

def leaves (base : Addr) : Marked → List (Addr × Mark)
  | .var m _ => [(base,m)]
  | .lam _ b => leaves (base ++ [.body]) b
  | .app _ f a => leaves (base ++ [.fn]) f ++ leaves (base ++ [.arg]) a

structure Row where
  binder : Mark
  columns : Branches (List (Addr × Mark))
  deriving DecidableEq, Repr

def scope (pos neg : Mark) (a : Addr) : Addr :=
  if (pos.origin ++ [Branch.body]).isPrefixOf neg.origin then a ++ [.body] else []

def column (t : Term) (s : Marked) (pos neg : Mark) (a : Addr) : Option (List (Addr × Mark)) := do
  let [(_,_,b)] := shells s t neg (scope pos neg a) | none
  return leaves [.body] b

/-- These source windows apply to a binder socket and two body sockets with
    a unique visible lambda per requested role. For nested input lambdas the
    requested inner copy must be under this actual outer copy. No variable's
    lexical owner is inspected while locating the window. -/
def locate (t : Term) (s : Marked) (tickets : Sockets) (i : Bool) : Option Row := do
  let pos := tickets.positive.get i
  let [(a,owner,_)] := shells s t pos [] | none
  return ⟨owner,⟨← column t s pos tickets.negative.first a,← column t s pos tickets.negative.second a⟩⟩

structure Hit where
  path : Addr
  varMark : Mark
  binder : Mark
  deriving DecidableEq, Repr

abbrev Answer := Branches (List Hit)

def Row.queries (row : Row) : Ports :=
  let arms : Branches (List Mark) := ⟨row.columns.first.map Prod.snd,row.columns.second.map Prod.snd⟩
  ⟨arms,arms⟩

def Row.filter (row : Row) (wires : FanJointWitness.Cells) : Option Answer := do
  let col (j : Bool) : Option (List Hit) := do
    let ws ← wires j j
    return (row.columns.get j).filterMap fun (path,x) =>
      if (x,row.binder) ∈ ws then some ⟨path,x,row.binder⟩ else none
  return ⟨← col false,← col true⟩

def now (row : Row) (s : Marked) := (observe? row.queries s).bind row.filter
def later (row : Row) (s u : Marked) := (CheckpointReportWords.read row.queries s u).bind row.filter

theorem entry (ok : now row s = some ans) : h ∈ ans.get j ↔
    (h.path,h.varMark) ∈ row.columns.get j ∧ h.binder = row.binder ∧ owner s h.varMark = some h.binder := by
  obtain ⟨ws,seen,table⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,rfl⟩ := VariablePortReference.observed seen
  have eq : ans = ⟨_,_⟩ := (Option.some.inj (show some (Branches.mk _ _) = some ans from table)).symm
  have cut : ans.get j = (row.columns.get j).filterMap (fun (p,x) =>
      if (x,row.binder) ∈ row.queries.cell s j j then some (Hit.mk p x row.binder) else none) := by
    rw [eq]; cases j <;> rfl
  rw [cut,List.mem_filterMap]
  constructor
  · rintro ⟨⟨p,x⟩,mem,hit⟩
    change (if (x,row.binder) ∈ row.queries.cell s j j then some (Hit.mk p x row.binder) else none) = some h at hit
    split at hit <;> try contradiction
    rename_i wire
    cases hit
    exact ⟨mem,rfl,(VariablePortReference.mem_cell.mp wire).2⟩
  · cases h with | mk p x b =>
    rintro ⟨mem,rfl,bound⟩
    have query : x ∈ (row.queries.positive.get j) := by
      cases j <;> exact List.mem_map.mpr ⟨_,mem,rfl⟩
    have hit := (VariablePortReference.mem_cell (p := row.queries) (i := j) (j := j)).mpr ⟨⟨query,query⟩,bound⟩
    exact ⟨(p,x),mem,by simp [hit]⟩

theorem delayed_iff (closed : t.Closed) (start : run (initial t) pre = some s) (tail : run s xs = some u) :
    later row s u = some ans ↔ now row s = some ans ∧ DescendantPortReport.Represented row.queries s xs := by
  simp only [later,now,Option.bind_eq_some_iff,CheckpointReportWords.exact closed start tail]
  constructor
  · rintro ⟨rows,⟨ok,live⟩,out⟩; exact ⟨⟨rows,ok,out⟩,live⟩
  · rintro ⟨⟨rows,ok,out⟩,live⟩; exact ⟨rows,⟨ok,live⟩,out⟩

theorem immediate (closed : t.Closed) (start : run (initial t) pre = some s) : later row s s = now row s := by
  apply Option.ext; intro ans
  simp only [later,now,Option.bind_eq_some_iff,CheckpointReportWords.read_eq start (show run s [] = some s from rfl),
    DescendantPortReport.immediate closed start]

/-- Stable geometry within the selected negative lambda. Rows and columns
    continue to name the producing sockets; raw copy words stay in Hit. -/
def paths (ans : Answer) : Branches (List Addr) := ⟨ans.first.map Hit.path,ans.second.map Hit.path⟩
def marks (ans : Answer) (j : Bool) := (ans.get j).map fun h => (h.varMark,h.binder)
def cells (a : Bool → Answer) : FanJointWitness.Cells := fun i j => some (marks (a i) j)

end S8S10.PortOrigin.LambdaSocketRows
