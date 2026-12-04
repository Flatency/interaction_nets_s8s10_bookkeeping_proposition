import S8S10.SourceReportSchedules
import S8S10.SubdividedSourcePorts

namespace S8S10.PortOrigin.RecursiveCopyScope

open SocketCausality (Tree)
open Source (Addr)
open SubdividedSourcePorts (Fork Scope original copySide column)
open ProducerBindingTransport (Key)
open SourceReportSchedules (Reports)

abbrev lamCopy := actionOf .lam .dupNeg false
abbrev comm := actionOf .dupPos .dupNeg false

/-- The binder auxiliary of a copied lambda and its two native branches. -/
structure Front where
  object : Tree
  splitter : Tree
  order : Branches Bool
  deriving DecidableEq

def front : Tree → Option Front
  | .output a slot obj fork => do
    guard (a == lamCopy)
    let (false,0,order) ← PropagatedSocket.frontLayout a slot | none
    return ⟨obj,fork,order⟩
  | _ => none

def forkId (g : Net Tag) (x : Tree) : Option Nat := do
  let .input n@(.fork _ _) := x | none
  let (id,.dupNeg) ← SocketCausality.resolve g n | none
  return id

def orient (f : Fork) (bs : Branches Bool) : Branches (List Addr) :=
  ⟨f.sides.get bs.first,f.sides.get bs.second⟩

/-- A beta whose function and actual argument are the two source lambdas.
    The two original splitters must be wired to their binders in the input. -/
def root (t : Term) (g : Net Tag) (l : Front) (neg : Tree) : Option Scope := do
  let .input (.lambda lam) := l.object | none
  let part ← original g l.splitter
  let vars ← original g neg
  let cut := part.owner.dropLast
  guard (vars.owner == lam && part.owner == cut ++ [.fn] && lam == cut ++ [.arg])
  guard (ForkChainMeeting.rootFork g t part.owner == some (← forkId g l.splitter))
  guard (ForkChainMeeting.rootFork g t lam == some (← forkId g neg))
  return ⟨cut,lam,orient part l.order,part.sides.first ++ part.sides.second,vars.sides⟩

/-- Follow a lambda copy and the matching residual of the *earlier* COMM.
    Check both inherited branches and the compiler edge into the new
    splitter. The argument of this function contains no current choice. -/
def child (g : Net Tag) (l parent : Front) (a : Action) (slot : Nat) (w : Scope) : Option Scope := do
  guard (a == comm)
  let .output base k obj fork := l.object | none
  guard (base == lamCopy && obj == parent.object && fork == parent.splitter)
  let branch ← copySide base k false .lam
  let atOld ← copySide a slot true .dupNeg
  guard (parent.order.get atOld == branch)
  let pid ← forkId g fork
  let cid ← forkId g l.splitter
  guard (g.HasWire (.port pid (if branch then 2 else 1)) (.port cid 0))
  let part ← original g l.splitter
  let whole := w.rows.get atOld
  guard (part.owner == w.cut ++ [.fn] && part.sides.first ++ part.sides.second == whole)
  return ⟨w.cut,w.object,orient part l.order,whole,
    ⟨w.columns.get (← column slot atOld false),w.columns.get (← column slot atOld true)⟩⟩

/-- Recurse strictly on the ancestors of the negative principal.
    The output also records how many source fork edges were followed. -/
def locate (t : Term) (g : Net Tag) (pos : Tree) : Tree → Option (Nat × Scope)
  | neg@(.input _) => do return (0,← root t g (← front pos) neg)
  | .output a slot prev neg => do
    let (depth,w) ← locate t g prev neg
    return (depth+1,← child g (← front pos) (← front prev) a slot w)

def report (t : Term) (g : Net Tag) (k : Key) := do
  let (_,scope) ← locate t g k.1 k.2
  let u ← FiniteSourceHistory.step (FiniteSourceHistory.initial t) scope.cut
  return ([scope.cut],scope.table u)

def reports : Reports := fun t g k xs out => report t g k = some (xs,out)
abbrev reader := SourceReportSchedules.reader reports

theorem consistent : SourceReportSchedules.Consistent reports := by
  rintro _ _ _ _ _ ⟨_,_,l,a⟩ ⟨_,_,h,b⟩
  cases Option.some.inj (l.symm.trans h)
  exact Option.some.inj (a.symm.trans b)

theorem finite : SourceFiniteAgreement.Law reader := SourceReportSchedules.law consistent

/-- All four lists are evaluated on one marked beta successor. The
    characterization includes empty cells in both directions. -/
theorem graph_entry {t : Term} (ct : t.Closed) (read : reader t r p n ps out) :
    ∃ (k : Key) (depth : Nat) (w : Scope) (u : Development.Marked), ProducerBindingTransport.key r p n = some k ∧
      locate t r.initialNet k.1 k.2 = some (depth,w) ∧ ps = [w.cut] ∧
      FiniteSourceHistory.step (FiniteSourceHistory.initial t) w.cut = some u ∧
      (∃ g : Lamping.AG.ActualNet (Lamping.AG.Boundary (LampingProjection.encode t)),
        Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (LampingProjection.encode t)) g ∧
        Lamping.AG.Matches g.net (.inl ()) (LampingProjection.encode u.erase)) ∧
      ∀ g : Lamping.AG.ActualNet (Lamping.AG.Boundary (LampingProjection.encode t)),
        Lamping.AG.Matches g.net (.inl ()) (LampingProjection.encode u.erase) →
        ∀ i j mv mb, LampingMarkedWireCheck.Entry out i j (mv,mb) ↔
          mv ∈ w.variables j ∧ mb ∈ w.binders i ∧ ∃ v b,
            LampingSourceTableReader.markedPair u (v,b) = some (mv,mb) ∧
            LampingProjection.AccessBinds g.net (.inl ()) v b := by
  obtain ⟨k,named,rep⟩ := read
  obtain ⟨⟨depth,w⟩,hit,rep⟩ := Option.bind_eq_some_iff.mp rep
  obtain ⟨u,fire,rep⟩ := Option.bind_eq_some_iff.mp rep
  cases Option.some.inj rep
  obtain ⟨g,schemas,_,path,matched⟩ := LampingProjection.realize_first ct fire
  exact ⟨k,depth,w,u,named,hit,rfl,fire,⟨g,⟨schemas,path⟩,matched⟩,fun _ m _ _ _ _ => w.graph_entry m⟩

end S8S10.PortOrigin.RecursiveCopyScope
