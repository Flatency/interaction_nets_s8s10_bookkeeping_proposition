import S8S10.GroupedSelfBlocked

namespace S8S10.PortOrigin.GroupedResidualSource

open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (initial run)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)
open SourceMarkWords (address? code)
open VariablePortReference (owner)
open MarkedScopeOrder (path)
open GroupedSelfLive (src script)

/-- Locate the lambda carrying this complete copy mark. -/
def lambdaBody (s : Marked) (m : Mark) : Option (Addr × Marked) := do
  let p ← address? s (code m)
  let .lam n body ← subtree s p | none
  guard (n == m)
  return (p,body)

/-- The positive principal identifies a binder. The negative principal
    identifies a lambda body. Inspect every variable below that body
    and retain the actual lexical wires ending at the positive binder. -/
def cells (s : Marked) (positive negative : Bool → Mark) : FanJointWitness.Cells := fun i j => do
  let _ ← lambdaBody s (positive i)
  let (_,body) ← lambdaBody s (negative j)
  return (AffineReturnPorts.leaves body).filterMap fun v =>
    if owner s v == some (positive i) then some (v,positive i) else none

theorem located (hit : lambdaBody s m = some (p,b)) : subtree s p = some (.lam m b) := by
  obtain ⟨a,_,h⟩ := Option.bind_eq_some_iff.mp hit
  cases sub : subtree s a with
  | none => simp [sub] at h
  | some z =>
    cases z with
    | var | app => simp [sub] at h
    | lam n body =>
      cases ok : n == m with
      | false => simp [sub,show n ≠ m by simpa using ok,guard] at h; contradiction
      | true =>
        obtain rfl := beq_iff_eq.mp ok
        obtain ⟨rfl,rfl⟩ : a = p ∧ body = b := by simpa [sub,guard] using h
        exact sub

private theorem as_mark (hit : subtree s p = some (.lam m b)) : markAt s p = some m := by
  simpa using (DynamicBinderPorts.under hit []).trans (show markAt (.lam m b) [] = some m from rfl)

theorem member (seen : cells s pos neg i j = some ws) :
    (x,b) ∈ ws ↔ b = pos i ∧ owner s x = some b ∧
      ∃ a body, lambdaBody s (neg j) = some (a,body) ∧ VariableCopyBirth.Var body x := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨⟨a,body⟩,bodyAt,v⟩ := Option.bind_eq_some_iff.mp h
  cases v
  constructor
  · intro mem
    obtain ⟨z,hz,zval⟩ := List.mem_filterMap.mp mem
    split at zval <;> try contradiction
    cases zval
    exact ⟨rfl,beq_iff_eq.mp (by assumption),a,body,bodyAt,AffineReturnPorts.leaf_iff.mp hz⟩
  · rintro ⟨rfl,edge,p,c,here,var⟩
    cases Option.some.inj (bodyAt.symm.trans here)
    exact List.mem_filterMap.mpr ⟨x,AffineReturnPorts.leaf_iff.mpr var,by simp [edge]⟩

/-- An occupied cell has two comparable lambda ancestors of the same
    variable, in every reachable snapshot and on every source script. -/
theorem comparable (ran : run (initial t) ps = some s) (yes : BindingChoice.binding (cells s pos neg) i j) :
    path (pos i) <+: path (neg j) ∨ path (neg j) <+: path (pos i) := by
  obtain ⟨ws,seen,present⟩ := (Option.any_eq_true ..).mp yes
  obtain ⟨⟨x,b⟩,mem⟩ := List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using present)
  obtain ⟨rfl,edge,a,body,hit,var⟩ := (member seen).mp mem
  obtain ⟨v,_,atV,_⟩ := VariableCopyBirth.var_iff.mp var
  have l := located hit
  have inBody : markAt s (a ++ .body :: v) = some x := (DynamicBinderPorts.under l (.body :: v)).trans atV
  have encloses := (MarkedScopeOrder.prefix_iff (MarkedScopeOrder.reachable (FiniteSourceHistory.reach_of_run ran))
    (as_mark l) inBody).mpr (List.prefix_append ..)
  exact List.prefix_or_prefix_of_prefix (DirectSocketScope.ancestor ran edge) encloses

def outerUse : Bool → Addr
  | false => [.fn,.body,.body,.fn,.arg]
  | true => [.fn,.body,.body,.arg]

abbrev innerUse := Source.innerSite
def gateUse : Addr := [.arg,.body,.arg,.fn,.body,.body]
def variableOrigin : Addr := [.arg,.body,.arg,.arg]
def shellOrigin : Addr := [.arg,.body,.arg,.fn,.body]

def rowTicket (i : Bool) : Mark := ⟨[.arg],[outerUse i]⟩
def colTicket (b j : Bool) : Mark := ⟨shellOrigin,[outerUse j,innerUse b]⟩
def captured (b j : Bool) : Mark :=
  ⟨variableOrigin,[outerUse j,innerUse b,gateUse,outerUse j,innerUse b]⟩

def rowPath : Bool → Addr
  | false => [.body,.fn,.arg]
  | true => [.body,.arg]

def colPath (b j : Bool) : Addr := rowPath j ++ [.body,if b then .arg else .fn]

def snapshot := (run (initial src) (script false)).get (by decide +kernel)
theorem ran : run (initial src) (script false) = some snapshot := (Option.some_get _).symm

/-- The surviving row binder and gate lambda are located independently.
    After the gate beta its body is a single captured variable bound to
    the outer copy. The inner use still distinguishes the two gate lambdas. -/
theorem locations (b j : Bool) :
    (lambdaBody snapshot (rowTicket j)).map Prod.fst = some (rowPath j) ∧
    lambdaBody snapshot (colTicket b j) = some (colPath b j,.var (captured b j) 1) ∧
    Source.binderAt snapshot.erase (colPath b j ++ [.body]) = some (rowPath j) ∧
    owner snapshot (captured b j) = some (rowTicket j) := by
  cases b <;> cases j <;> decide +kernel

theorem full (b i j : Bool) : cells snapshot rowTicket (colTicket b) i j =
    some (if i = j then [(captured b j,rowTicket j)] else []) := by
  cases b <;> cases i <;> cases j <;> decide +kernel

theorem off (b : Bool) (ran_ : run (initial t) ps = some s) (ne : i ≠ j) :
    ¬ BindingChoice.binding (cells s rowTicket (colTicket b)) i j := by
  intro yes
  have order := comparable ran_ yes
  have apart : ¬ (path (rowTicket i) <+: path (colTicket b j) ∨ path (colTicket b j) <+: path (rowTicket i)) := by
    cases i <;> cases j <;> first | contradiction | cases b <;> decide +kernel
  exact apart order

theorem selected (b : Bool) : BindingChoice.select (cells snapshot rowTicket (colTicket b)) = some true := by
  cases b <;> decide +kernel

theorem distinct_gates (i j b c : Bool) :
    (colTicket b i = colTicket c j ↔ i = j ∧ b = c) ∧ (captured b i = captured c j ↔ i = j ∧ b = c) := by
  cases i <;> cases j <;> cases b <;> cases c <;> decide +kernel

/-- The shorter source history opened only the two gates with matching
    outer and inner indices. Each fixed inner branch then has only one
    positive diagonal cell. No off-diagonal wire is manufactured. -/
def partialState := (run (initial src) (script true)).get (by decide +kernel)

theorem partial_ran : run (initial src) (script true) = some partialState := (Option.some_get _).symm

theorem partially_open (b i j : Bool) : cells partialState rowTicket (colTicket b) i j =
    some (if i = j ∧ j = b then [(captured b j,rowTicket j)] else []) := by
  cases b <;> cases i <;> cases j <;> decide +kernel

theorem partial_choice (b : Bool) : BindingChoice.select (cells partialState rowTicket (colTicket b)) = none := by
  cases b <;> decide +kernel

/-- Reverse the order of the four independent gate contractions. They
    arrive at the same marked snapshot, including all five copy addresses
    of each restored captured variable. -/
def alternate := GroupedSelfLive.prefix_ ++ [GroupedSelfLive.cut true false,GroupedSelfLive.cut false true,
  GroupedSelfLive.cut true true,GroupedSelfLive.cut false false]

theorem alternate_ran : run (initial src) alternate = some snapshot := by decide +kernel

/-- A graph matching the exposed snapshot has a literal lexical loop for
    exactly the same captured variable and row binder. -/
theorem graph_incidence {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B]
    [Lamping.Graph.FiniteNames W] {G : Lamping.Graph.Net Lamping.AG.signature N B W} {root : B}
    (matches_ : Lamping.AG.Matches G root (LampingProjection.encode snapshot.erase)) (b i j : Bool) :
    (∃ edges, LampingBindingCursor.LexicalLoop G root (colPath b j ++ [.body]) (rowPath i) edges) ↔
      BindingChoice.binding (cells snapshot rowTicket (colTicket b)) i j := by
  rw [← LampingBindingCursor.binding_iff matches_,(locations b j).2.2.1]
  cases i <;> cases j <;> simp [BindingChoice.binding,full,rowPath]

end S8S10.PortOrigin.GroupedResidualSource
