import S8S10.SpreadCopyOrigins
import S8S10.ForkChainSchedule

namespace S8S10.PortOrigin.SpreadCopyMeeting

open Compiler.CompiledForks (Origin rootLookup)
open CompilerForkPath (first linked arm)
open SpreadCopyOrigins (Object atNode OriginAt)
open Source (Addr subtermAt)
open Schedule (Steps)

structure Tip where
  obj : Object
  leaf : Nat
  deriving DecidableEq, Repr

def Tip.path (tip : Tip) := tip.obj.choices.reverse

def Tip.get (lab : Option OriginAt) (side : LamSide) : Option Tip := do
  let .front obj s leaf ← lab | none
  if s = side then some ⟨obj,leaf⟩ else none

theorem Tip.get_iff : Tip.get lab side = some tip ↔ lab = some (.front tip.obj side tip.leaf) := by
  cases tip
  cases lab with
  | none => simp [Tip.get]
  | some l => cases l <;> simp [Tip.get,and_left_comm]

structure Site where
  pos : Tip
  neg : Tip
  fork : Origin
  argument : Term
  body : Term

def Site.cut (m : Site) := m.fork.owner.dropLast
def Site.owner (m : Site) := m.pos.obj.location.drop (m.cut.length + 1)
def Site.inside (m : Site) : Addr := (m.neg.obj.location ++ [Branch.body]).drop (m.pos.obj.location.length + 1)

/-- Start both descents on the binder's actual compiler wire. The inputs
    name no common terminal fork, physical request, or rewrite choice. -/
structure Check (g : Net Tag) (t : Term) (fork : Nat → Option Origin) (m : Site) : Prop where
  left : linked g fork m.pos.path m.pos.leaf = true
  right : linked g fork m.neg.path m.neg.leaf = true
  leftRoot : ForkChainMeeting.rootFork g t m.fork.owner = some (first m.pos.path m.pos.leaf)
  rightRoot : ForkChainMeeting.rootFork g t m.fork.owner = some (first m.neg.path m.neg.leaf)
  branches : m.pos.path.map Prod.snd = m.neg.path.map Prod.snd
  fn : m.fork.owner = m.cut ++ [.fn]
  redex : subtermAt t m.cut = some (.app (.lam m.fork.body) m.argument)
  positive : m.pos.obj.location = (m.cut ++ [.arg]) ++ m.owner
  negative : m.neg.obj.location ++ [.body] = m.pos.obj.location ++ .body :: m.inside
  binder : subtermAt m.argument m.owner = some (.lam m.body)
  use : subtermAt m.body m.inside = some (.var (m.inside.count .body))

private instance : Decidable (Check g t fork m) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a,b,c,d,e,f,h,i,j,k,l⟩ => ⟨a,b,c,d,e,f,h,i,j,k,l⟩,
      fun x => ⟨x.left,x.right,x.leftRoot,x.rightRoot,x.branches,x.fn,x.redex,x.positive,x.negative,x.binder,x.use⟩⟩

private instance (r : RefState) (p n : Nat) : Decidable (HistoryOracle.LiveFan r p n) := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  infer_instance

def locate (r : RefState) (p n : Nat) : Option Site := do
  let t ← r.source?
  let left ← Tip.get (atNode r p .dupPos) .binder
  let right ← Tip.get (atNode r n .dupNeg) .body
  let d ← SourcePlacementRecovery.fork? r left.leaf
  let cut := d.owner.dropLast
  let .app _ arg ← subtermAt t cut | none
  let .lam b ← subtermAt arg (left.obj.location.drop (cut.length+1)) | none
  let m : Site := ⟨left,right,d,arg,b⟩
  if HistoryOracle.LiveFan r p n ∧ Check r.initialNet t (SourcePlacementRecovery.fork? r) m then some m else none

theorem located (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m) :
    atNode r p .dupPos = some (.front m.pos.obj .binder m.pos.leaf) ∧
    atNode r n .dupNeg = some (.front m.neg.obj .body m.neg.leaf) ∧
    rootLookup A t m.pos.leaf = some m.fork ∧ HistoryOracle.LiveFan r p n ∧
    Check (compileRoot A t) t (rootLookup A t) m := by
  have fork := funext (SourcePlacementRecovery.fork_of_steps ct pre)
  simp only [locate,RefState.source_of_steps ct pre,RefState.initialNet_of_steps pre,fork] at hit
  change (Tip.get (atNode r p .dupPos) .binder >>= _) = _ at hit
  obtain ⟨l,pos,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,neg,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨d,look,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨red,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases red with
  | app fn arg =>
    obtain ⟨argTerm,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases argTerm with
    | lam b =>
      dsimp only at hit
      split at hit
      · rename_i valid
        cases hit
        exact ⟨Tip.get_iff.mp pos,Tip.get_iff.mp neg,look,valid⟩
      · contradiction
    | _ => contradiction
  | _ => contradiction

theorem leaf_eq (ct : t.Closed) (h : Check (compileRoot A t) t (rootLookup A t) m) : m.pos.leaf = m.neg.leaf :=
  (ForkChainSchedule.path_unique (compileRoot_wellFormed A t ct) h.left h.right
    (Option.some.inj (h.leftRoot.symm.trans h.rightRoot)) h.branches).2

def table (u : Development.Marked) (m : Site) :=
  SourceEventCells.probe u m.cut m.owner m.inside (arm m.fork) (arm m.fork)

def query (r : RefState) (p n : Nat) : Option Bool := do
  let m ← locate r p n
  let t ← r.source?
  let u ← FiniteSourceHistory.step (FiniteSourceHistory.initial t) m.cut
  BindingChoice.select (table u m)

theorem source_cells (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m) :
    ∃ u, FiniteSourceHistory.step (FiniteSourceHistory.initial t) m.cut = some u ∧
      (∀ i j, table u m i j = some ((arm m.fork i).filter (arm m.fork j).contains)) ∧
      BindingChoice.select (table u m) = some true := by
  obtain ⟨_,_,fork,_,h⟩ := located ct pre hit
  exact CompiledForkCells.lexical_split fork h.fn h.redex ⟨_,h.binder,h.use⟩

theorem answer (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m) :
    query r p n = some true := by
  obtain ⟨u,fire,_,ann⟩ := source_cells ct pre hit
  simp [query,hit,RefState.source_of_steps ct pre,fire,ann]

theorem candidate (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m) :
    FrontCopyFanHistory.compareRequests r p n = true := by
  obtain ⟨pos,neg,_,live,h⟩ := located ct pre hit
  rw [FrontCopyFanHistory.compare_eq ct pre live]
  simp [FrontCopyReplay.oracle,SpreadCopyOrigins.records ct pre pos,SpreadCopyOrigins.records ct pre neg,
    OriginAt.render,GroupedRequestOrigins.decision,GroupedRequestOrigins.Label.request,leaf_eq ct h]

private theorem kept (pre : Schedule.Trace (RefFire o) fs r u) (live : (i,tag) ∈ r.net.nodes)
    (away : NestedSpreadAncestry.Keeps i fs) :
    SpreadCopyOrigins.history base u.past i tag = SpreadCopyOrigins.history base r.past i tag := by
  induction pre with
  | nil => rfl
  | @cons r f v fs u edge _ ih =>
    obtain ⟨x,y⟩ := away f (.head _)
    cases edge
    rw [ih (contract_retains_node live x y) (fun e he => away e (.tail _ he))]
    simp only [frameOf] at x y
    simp [SpreadCopyOrigins.history,frameOf,Net.lt_nextId_of_mem live,x,y]

private theorem active_waits (delay : Schedule.Trace (RefFire o) fs r u) (live : HistoryOracle.LiveFan r p n)
    (pos : NestedSpreadAncestry.Keeps p fs) (neg : NestedSpreadAncestry.Keeps n fs) : HistoryOracle.LiveFan u p n := by
  induction delay with
  | nil => exact live
  | @cons r f v fs u edge tail ih =>
    apply ih _ (fun e he => pos e (.tail _ he)) (fun e he => neg e (.tail _ he))
    cases edge
    exact live.after_disjoint ⟨(pos _ (.head _)).1,(pos _ (.head _)).2,
      (neg _ (.head _)).1,(neg _ (.head _)).2⟩

/-- Any finite disjoint delay preserves this very source description.
    The delay may itself contain fan/fan interactions and use any oracle. -/
theorem waits (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) (delay : Schedule.Trace (RefFire o) fs r u)
    (pos : NestedSpreadAncestry.Keeps p fs) (neg : NestedSpreadAncestry.Keeps n fs) :
    locate u p n = some m := by
  obtain ⟨_,_,_,live,_⟩ := located ct pre hit
  obtain ⟨_,run,_⟩ := pre.labels
  have reach := (run.append delay).steps
  have keptLive := active_waits delay live pos neg
  have base₁ := funext (SourcePlacementRecovery.fork_of_steps ct pre)
  have base₂ := funext (SourcePlacementRecovery.fork_of_steps ct reach)
  simp only [locate,atNode,base₁,base₂,RefState.source_of_steps ct pre,RefState.source_of_steps ct reach,
    RefState.initialNet_of_steps pre,RefState.initialNet_of_steps reach,live,keptLive,true_and,
    kept delay live.2.1 pos,kept delay live.2.2.1 neg] at hit ⊢
  exact hit

theorem port_groups (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m)
    (i : Bool) :
    GroupedRequestOrigins.Label.ports (FrontCopyReplay.records r p .dupPos) i =
      some ((GroupedRequestMachine.absoluteUses m.fork i).map fun v =>
        (⟨⟨m.pos.obj.location,[]⟩,.binder,⟨v,[]⟩⟩ : Lineage.Port)) ∧
    GroupedRequestOrigins.Label.ports (FrontCopyReplay.records r n .dupNeg) i =
      some ((GroupedRequestMachine.absoluteUses m.fork i).map fun v =>
        (⟨⟨m.neg.obj.location,[]⟩,.body,⟨v,[]⟩⟩ : Lineage.Port)) := by
  obtain ⟨pos,neg,fork,_,h⟩ := located ct pre hit
  exact ⟨SpreadCopyOrigins.ports ct pre pos h.left fork i,
    SpreadCopyOrigins.ports ct pre neg h.right (leaf_eq ct h ▸ fork) i⟩

end S8S10.PortOrigin.SpreadCopyMeeting
