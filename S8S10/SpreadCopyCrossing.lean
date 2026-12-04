import S8S10.SpreadCopySourceSearch

namespace S8S10.PortOrigin.SpreadCopyCrossing

open Source (Addr subtermAt)
open Compiler.CompiledForks (Origin rootLookup)
open CompilerForkPath (arm first linked)
open GroupedRequestMachine (rootRequest absoluteUses)
open SpreadCopyOrigins (atNode)
open SpreadCopyMeeting (Tip)
open Schedule (Steps)

/-- The positive front faces the original binder tree of the lambda being
    copied. The outer fork ranges over copies, the inner over bound uses. -/
structure Site where
  pos : Tip
  innerId : Nat
  outer : Origin
  inner : Origin
  arg : Term

def Site.cut (m : Site) := m.outer.owner.dropLast
def Site.owner (m : Site) := m.pos.obj.location.drop (m.cut.length+1)

structure Check (g : Net Tag) (t : Term) (fork : Nat → Option Origin) (m : Site) : Prop where
  path : linked g fork m.pos.path m.pos.leaf = true
  root : ForkChainMeeting.rootFork g t m.outer.owner = some (first m.pos.path m.pos.leaf)
  fn : m.outer.owner = m.cut ++ [.fn]
  arg : m.inner.owner = (m.cut ++ [.arg]) ++ m.owner
  object : m.pos.obj.location = m.inner.owner
  redex : subtermAt t m.cut = some (.app (.lam m.outer.body) m.arg)

private instance : Decidable (Check g t fork m) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,fun h => ⟨h.path,h.root,h.fn,h.arg,h.object,h.redex⟩⟩

private instance (r : RefState) (p n : Nat) : Decidable (HistoryOracle.LiveFan r p n) := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  infer_instance

def locate (r : RefState) (p n : Nat) : Option Site := do
  let t ← r.source?
  let front ← Tip.get (atNode r p .dupPos) .binder
  let .fork innerId ← atNode r n .dupNeg | none
  let outer ← SourcePlacementRecovery.fork? r front.leaf
  let inner ← SourcePlacementRecovery.fork? r innerId
  let .app _ arg ← subtermAt t outer.owner.dropLast | none
  let m : Site := ⟨front,innerId,outer,inner,arg⟩
  if HistoryOracle.LiveFan r p n ∧ Check r.initialNet t (SourcePlacementRecovery.fork? r) m then some m else none

theorem located (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m) :
    atNode r p .dupPos = some (.front m.pos.obj .binder m.pos.leaf) ∧ atNode r n .dupNeg = some (.fork m.innerId) ∧
    rootLookup A t m.pos.leaf = some m.outer ∧ rootLookup A t m.innerId = some m.inner ∧
    HistoryOracle.LiveFan r p n ∧ Check (compileRoot A t) t (rootLookup A t) m := by
  have fork := funext (SourcePlacementRecovery.fork_of_steps ct pre)
  simp only [locate,RefState.source_of_steps ct pre,RefState.initialNet_of_steps pre,fork] at hit
  change (Tip.get (atNode r p .dupPos) .binder >>= _) = _ at hit
  obtain ⟨left,pos,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨neg,hn,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases neg with
  | fork innerId =>
    obtain ⟨d,hd,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨e,he,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨sub,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases sub with
    | app fn arg =>
      dsimp only at hit
      split at hit
      · rename_i valid
        cases hit; exact ⟨Tip.get_iff.mp pos,hn,hd,he,valid⟩
      · contradiction
    | _ => contradiction
  | _ => contradiction

def table (m : Site) (u : Development.Marked) :=
  SourceEventCells.nestedProbe u m.cut m.owner (arm m.outer) (arm m.inner)

def query (r : RefState) (p n : Nat) : Option Bool := do
  let m ← locate r p n
  let t ← r.source?
  let u ← FiniteSourceHistory.step (FiniteSourceHistory.initial t) m.cut
  BindingChoice.select (table m u)

theorem source_cells (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m) :
    ∃ u, FiniteSourceHistory.step (FiniteSourceHistory.initial t) m.cut = some u ∧
      (∀ i j, table m u i j = some (SourceEventCells.pairs (arm m.outer i) (arm m.inner j))) ∧
      BindingChoice.select (table m u) = some false := by
  obtain ⟨_,_,outer,inner,_,h⟩ := located ct pre hit
  exact CompiledForkCells.nested_forks outer inner h.fn h.arg h.redex

theorem answer (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m) :
    query r p n = some false := by
  obtain ⟨u,fire,_,comm⟩ := source_cells ct pre hit
  simp [query,hit,RefState.source_of_steps ct pre,fire,comm]

private theorem request_at {id : Nat} (fork : rootLookup A t id = some d) :
    ∃ q, rootRequest A t id = some q ∧ q.owner = .source d.owner ∧ ∀ b, q.uses.get b = absoluteUses d b := by
  have mem := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨d,fork⟩)
  obtain ⟨q,req⟩ := Option.isSome_iff_exists.mp ((GroupedRequestMachine.rootRequest_domain ..).mpr mem)
  obtain ⟨leaf,found,loc,_,groups⟩ := GroupedRequestMachine.rootRequest_lexical req
  cases Option.some.inj (found.symm.trans fork)
  exact ⟨q,req,loc,fun i => (groups i).1⟩

theorem candidate (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m) :
    FrontCopyFanHistory.compareRequests r p n = false := by
  obtain ⟨pos,neg,outer,inner,live,h⟩ := located ct pre hit
  obtain ⟨q,hq,l,_⟩ := request_at outer
  obtain ⟨z,hz,j,_⟩ := request_at inner
  have ne : m.outer.owner ≠ m.inner.owner := by simp [h.fn,h.arg,List.append_assoc]
  rw [FrontCopyFanHistory.compare_eq ct pre live]
  simp [FrontCopyReplay.oracle,SpreadCopyOrigins.records ct pre pos,SpreadCopyOrigins.records ct pre neg,
    SpreadCopyOrigins.render_fork hz,SpreadCopyOrigins.render_front hq,
    GroupedRequestOrigins.decision,GroupedRequestOrigins.Label.request,l,j,ne]

/-- The two kinds of sockets supply different coordinates. Unpack the
    binder's stored use groups and the moving front's decoded branch ports. -/
def portRectangle (rows cols : List Addr → List Addr) (g : Net GroupedRequestMachine.Node)
    (u : Development.Marked) (event owner : Addr) (p n : Nat) (i j : Bool) := do
  let some (.core .dupPos pos) := g.nodes.lookup p | none
  let some (.core .dupNeg (some (.fork inner))) := g.nodes.lookup n | none
  let pins ← GroupedRequestOrigins.Label.ports pos i
  let copies := rows (pins.map fun (pin : Lineage.Port) => pin.request.origin)
  SourceEventCells.nestedProbe u event owner (fun _ => copies) (fun _ => cols (inner.uses.get j)) i j

theorem rectangle (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m)
    (rows cols : List Addr → List Addr) (u : Development.Marked) (event owner : Addr) :
    portRectangle rows cols (FrontCopyReplay.decode r) u event owner p n = SourceEventCells.nestedProbe u event owner
      (fun i => rows (absoluteUses m.outer i)) (fun j => cols (absoluteUses m.inner j)) := by
  obtain ⟨pos,neg,outer,inner,live,h⟩ := located ct pre hit
  obtain ⟨z,hz,_,groups⟩ := request_at inner
  funext i j
  unfold portRectangle
  rw [ForkChainPhysical.lookup_node ct pre live.2.1,ForkChainPhysical.lookup_node ct pre live.2.2.1,
    SpreadCopyOrigins.records ct pre neg,SpreadCopyOrigins.render_fork hz]
  dsimp only
  rw [SpreadCopyOrigins.ports ct pre pos h.path outer i]
  simp [SourceEventCells.nestedProbe,groups,List.map_map,Function.comp_def]

def read (g : Net GroupedRequestMachine.Node) (m : Site) (u : Development.Marked) (p n : Nat) :=
  portRectangle (List.map (List.drop (m.outer.owner.length+1))) (List.map (List.drop (m.inner.owner.length+1)))
    g u m.cut m.owner p n

theorem physical_table (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m)
    (u : Development.Marked) : read (FrontCopyReplay.decode r) m u p n = table m u := by
  rw [read,rectangle ct pre hit]
  have strip (x y : Addr) : (x ++ .body :: y).drop (x.length+1) = y := by
    rw [List.drop_append,List.drop_of_length_le (by omega)]; simp
  simp [table,ForkChainLabels.absolute_arm,List.map_map,Function.comp_def,strip]

end S8S10.PortOrigin.SpreadCopyCrossing
