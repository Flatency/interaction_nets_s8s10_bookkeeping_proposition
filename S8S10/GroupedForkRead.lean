import S8S10.ForkChildReference
import S8S10.FanJointWitness
import S8S10.ProducerBindingTransport

namespace S8S10.PortOrigin.GroupedForkRead

open Source (Addr binderAt subtermAt)
open Development (Mark Marked)
open CompilerForkPath (arm)
open ForkChildReference (Proposal)
open ForkChildWindow (relative)
open FiniteSourceHistory (step initial run)
open SocketCausality (atNode)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps)
open FanJointWitness (Cells)
open RepeatedSource (markAt)

/-- The moving front may be the original lambda-spread output or may have
    crossed a chain of compiler forks. Empty and nonempty paths use the same
    root and edge checks. All input IDs are in the shared initial net. -/
structure Located (r : RefState) (p n : Nat) (t : Term) (m : Proposal) : Prop where
  active : HistoryOracle.LiveFan r p n
  source : r.source? = some t
  outer : SourcePlacementRecovery.fork? r m.outer.inputId = some m.outer.origin
  inner : SourcePlacementRecovery.fork? r m.inner.inputId = some m.inner.origin
  ancestors : ∀ e ∈ m.parents, SourcePlacementRecovery.fork? r e.2.inputId = some e.2.origin
  linked : CompilerForkPath.linked r.initialNet (SourcePlacementRecovery.fork? r) m.path m.inner.inputId = true
  root : ForkChainMeeting.rootFork r.initialNet t m.inner.origin.owner =
    some (CompilerForkPath.first m.path m.inner.inputId)
  redex : subtermAt t m.cut = some (.app (.lam m.outer.origin.body) m.actual)
  fn : m.outer.origin.owner = m.cut ++ [.fn]
  arg : m.inner.origin.owner = (m.cut ++ [.arg]) ++ m.owner
  positive : atNode r p .dupPos = some m.positive
  negative : atNode r n .dupNeg = some m.inner.tree
  ports : ∀ i, relative r p .dupPos m.outer.origin.owner i = some (arm m.outer.origin i) ∧
    relative r n .dupNeg m.inner.origin.owner i = some (arm m.inner.origin i)

theorem of_valid (v : ForkChildReference.Valid r p n t m) : Located r p n t m :=
  ⟨v.active,v.source,v.outer,v.inner,v.ancestors,v.linked,v.root,v.redex,v.fn,v.arg,v.positive,v.negative,v.ports⟩

def useMark (m : Proposal) (v : Addr) : Mark := ⟨m.outer.origin.owner ++ .body :: v,[]⟩
def leafMark (m : Proposal) (p : Addr) : Mark := ⟨m.inner.origin.owner ++ .body :: p,[]⟩
def lambdaMark (m : Proposal) : Mark := ⟨m.inner.origin.owner,[]⟩
def wire (m : Proposal) (v p : Addr) :=
  (Lineage.inserted (useMark m v) (leafMark m p),Lineage.inserted (useMark m v) (lambdaMark m))

def cells (m : Proposal) : Cells := fun i j =>
  some ((SourceEventCells.pairs (arm m.outer.origin i) (arm m.inner.origin j)).map fun (v,p) => wire m v p)

/-- A marked beta window may have moved to another address. Only the
    lambda, uses, selected variables and their lexical owners are tested. -/
structure Window (m : Proposal) (s : Marked) (cut : Addr) where
  app : Mark
  body : Marked
  arg : Marked
  redex : RepeatedLocalHistory.subtree s cut = some (.app app (.lam ⟨m.outer.origin.owner,[]⟩ body) arg)
  binder : markAt arg m.owner = some (lambdaMark m)
  rows : ∀ i v, v ∈ arm m.outer.origin i →
    subtermAt body.erase v = some (.var (v.count .body)) ∧ markAt body v = some (useMark m v)
  columns : ∀ j p, p ∈ arm m.inner.origin j → CopiedSourceBinder.Owns arg.erase m.owner p ∧
    markAt arg (m.owner ++ .body :: p) = some (leafMark m p)

def readPair (u : Marked) (cut owner : Addr) (vp : Addr × Addr) : Option (Mark × Mark) := do
  let candidate := cut ++ (vp.1 ++ owner)
  let leaf := candidate ++ .body :: vp.2
  let actual ← binderAt u.erase leaf
  guard (actual = candidate)
  return (← markAt u leaf, ← markAt u actual)

/-- Read the physical arm lists first. Each surviving position contributes
    its marked variable and its actual lexical owner in the whole successor. -/
def observe (r : RefState) (p n : Nat) (m : Proposal) (u : Marked) (cut : Addr) : Cells := fun i j => do
  let rows ← relative r p .dupPos m.outer.origin.owner i
  let cols ← relative r n .dupNeg m.inner.origin.owner j
  (SourceEventCells.pairs rows cols).mapM (readPair u cut m.owner)

theorem readPair_eq (w : Window m s cut) (fire : step s cut = some u)
    (hv : v ∈ arm m.outer.origin i) (hp : p ∈ arm m.inner.origin j) :
    readPair u cut m.owner (v,p) = some (wire m v p) := by
  have row := w.rows _ _ hv
  have col := w.columns _ _ hp
  obtain ⟨lex,leaf,lam⟩ := CopiedSourceBinder.event fire w.redex col.1 row.1 row.1 row.2 row.2 col.2 w.binder
  have actual := lex.mpr rfl
  simp only [List.append_assoc] at actual leaf lam
  simp [readPair,List.append_assoc,actual,leaf,lam,wire,guard]

private theorem mapM_some {f : α → Option β} {g : α → β} {l : List α}
    (h : ∀ x ∈ l, f x = some (g x)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),List.map_cons]
    rfl

theorem observe_eq (loc : Located r p n t m) (w : Window m s cut) (fire : step s cut = some u) :
    observe r p n m u cut = cells m := by
  funext i j
  simp only [observe,(loc.ports i).1,(loc.ports j).2,Option.bind_eq_bind,Option.bind_some,cells]
  apply mapM_some
  rintro ⟨v,leaf⟩ mem
  obtain ⟨hv,hp⟩ := SourceEventCells.mem_pairs.mp mem
  exact readPair_eq w fire hv hp

def Read (t : Term) (r : RefState) (p n : Nat) (xs : List Addr) (table : Cells) : Prop :=
  ∃ m s cut u, Located r p n t m ∧ run (initial t) xs = some s ∧
    Nonempty (Window m s cut) ∧ step s cut = some u ∧ table = observe r p n m u cut

theorem value (h : Read t r p n xs table) : ∃ m, Located r p n t m ∧ table = cells m := by
  obtain ⟨m,s,cut,u,loc,_,⟨w⟩,fire,rfl⟩ := h
  exact ⟨m,loc,observe_eq loc w fire⟩

private theorem sub_append (t : Term) (p q : Addr) :
    subtermAt t (p ++ q) = (subtermAt t p).bind (fun x => subtermAt x q) := by
  induction p generalizing t with
  | nil => simp [subtermAt]
  | cons b p ih => cases t <;> cases b <;> first | exact ih _ | rfl

theorem initial_window (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (loc : Located r p n t m) : Nonempty (Window m (initial t) m.cut) := by
  have outer := CompiledForkCells.valid_lookup ((SourcePlacementRecovery.fork_of_steps ct pre _).symm.trans loc.outer)
  have inner := CompiledForkCells.valid_lookup ((SourcePlacementRecovery.fork_of_steps ct pre _).symm.trans loc.inner)
  have lam := SourceEventCells.inside_actual loc.redex (loc.arg ▸ inner.lambda)
  let b := CompiledForkBeta.stamp ((m.cut ++ [.fn]) ++ [.body]) m.outer.origin.body
  let a := CompiledForkBeta.stamp (m.cut ++ [.arg]) m.actual
  have red := (CompiledForkBeta.initial_subtree t m.cut).trans (congrArg _ loc.redex)
  refine ⟨⟨⟨m.cut,[]⟩,b,a,?_,?_,?_,?_⟩⟩
  · rw [loc.fn]; exact red
  · simpa only [a,lambdaMark,loc.arg] using CompiledForkBeta.mark_stamp m.actual (m.cut ++ [.arg]) m.owner lam
  · intro i v hv
    have valid := CompiledForkCells.valid_arm outer i v hv
    refine ⟨by simpa only [b,CompiledForkBeta.stamp_erase] using valid,?_⟩
    dsimp only [b]
    rw [CompiledForkBeta.mark_stamp _ _ _ valid]
    simp [useMark,loc.fn,List.append_assoc]
  · intro j p hp
    have leaf := CompiledForkCells.valid_arm inner j p hp
    have owned : CopiedSourceBinder.Owns m.actual m.owner p := ⟨_,lam,leaf⟩
    have atLeaf : subtermAt m.actual (m.owner ++ .body :: p) = some (.var (p.count .body)) := by
      rw [sub_append,lam]; exact leaf
    refine ⟨by simpa only [a,CompiledForkBeta.stamp_erase] using owned,?_⟩
    dsimp only [a]
    rw [CompiledForkBeta.mark_stamp _ _ _ atLeaf]
    simp [leafMark,loc.arg,List.append_assoc]

/-- An arbitrary legal expansion may expose the same marked redex at a
    different address. Contract it *there*, and read fresh global lexical
    links in its own successor. No equality between successors is required. -/
theorem read_relocated (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (loc : Located r p n t m) (legal : run (initial t) xs = some s)
    (residual : RepeatedLocalHistory.subtree s cut = RepeatedLocalHistory.subtree (initial t) m.cut) :
    Read t r p n xs (cells m) := by
  obtain ⟨origin⟩ := initial_window ct pre loc
  let w : Window m s cut := ⟨origin.app,origin.body,origin.arg,residual.trans origin.redex,
    origin.binder,origin.rows,origin.columns⟩
  obtain ⟨u,fire⟩ := CompiledForkBeta.step_here w.redex
  exact ⟨m,s,cut,u,loc,legal,⟨w⟩,fire,(observe_eq loc w fire).symm⟩

theorem read_initial (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (loc : Located r p n t m) : Read t r p n [] (cells m) :=
  read_relocated ct pre loc (s := initial t) rfl rfl

theorem select (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (h : Read t r p n xs table) :
    BindingChoice.select table = some false := by
  obtain ⟨m,loc,rfl⟩ := value h
  have outer := CompiledForkCells.valid_lookup ((SourcePlacementRecovery.fork_of_steps ct pre _).symm.trans loc.outer)
  have inner := CompiledForkCells.valid_lookup ((SourcePlacementRecovery.fork_of_steps ct pre _).symm.trans loc.inner)
  apply BindingChoice.select_by_occupancy false (fun _ _ => rfl)
  intro i j
  obtain ⟨v,hv⟩ := CompiledForkCells.populated outer i
  obtain ⟨p,hp⟩ := CompiledForkCells.populated inner j
  rw [BindingChoice.binding,Patch.supports_comm,cells]
  simp only [Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem,iff_true]
  exact ⟨_,List.mem_map_of_mem (SourceEventCells.mem_pairs.mpr ⟨hv,hp⟩)⟩

theorem agrees (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (read : Read t r p n xs table) (sel : BindingChoice.select table = some b) : compareRequests r p n = b := by
  obtain rfl : b = false := Option.some.inj (sel.symm.trans (select ct pre read))
  obtain ⟨m,loc,_⟩ := value read
  have apart : m.outer.origin.owner ≠ m.inner.origin.owner := by rw [loc.fn,loc.arg,List.append_assoc]; simp
  exact (FrontCopyFanHistory.compare_eq ct pre loc.active).trans
    (ForkChildWindow.local_comm ct pre m.chain loc.positive loc.negative apart)

theorem named (h : Read t r p n xs table) : (ProducerBindingTransport.key r p n).isSome = true := by
  obtain ⟨m,loc,_⟩ := value h
  exact Option.isSome_iff_exists.mpr ⟨(m.positive,m.inner.tree),ProducerBindingTransport.key_iff.mpr ⟨loc.positive,loc.negative⟩⟩

theorem Located.move (loc : Located r p n t m) (base : r.initialNet = u.initialNet)
    (active : HistoryOracle.LiveFan u a b) (pos : atNode r p .dupPos = atNode u a .dupPos)
    (neg : atNode r n .dupNeg = atNode u b .dupNeg) : Located u a b t m := by
  have src : r.source? = u.source? := congrArg (fun g => Readback.graphInput? (graphOf g)) base
  have forks : SourcePlacementRecovery.fork? r = SourcePlacementRecovery.fork? u := by
    funext id
    simp only [SourcePlacementRecovery.fork?,SourcePlacementRecovery.placement,src,base]
  refine ⟨active,src.symm.trans loc.source,forks ▸ loc.outer,forks ▸ loc.inner,forks ▸ loc.ancestors,
    ?_,base ▸ loc.root,loc.redex,loc.fn,loc.arg,pos.symm.trans loc.positive,neg.symm.trans loc.negative,?_⟩
  · rw [← base,← forks]; exact loc.linked
  · intro i
    simpa only [relative,pos,neg,base] using loc.ports i

private theorem transfer (h : Read t r p n xs table) (base : r.initialNet = u.initialNet)
    (active : HistoryOracle.LiveFan u a b) (pos : atNode r p .dupPos = atNode u a .dupPos)
    (neg : atNode r n .dupNeg = atNode u b .dupNeg) : Read t u a b xs table := by
  obtain ⟨m,s,cut,after_,loc,legal,⟨w⟩,fire,rfl⟩ := h
  have moved := loc.move base active pos neg
  exact ⟨m,s,cut,after_,moved,legal,⟨w⟩,fire,(observe_eq loc w fire).trans (observe_eq moved w fire).symm⟩

theorem read_congr (base : r.initialNet = u.initialNet) (left : HistoryOracle.LiveFan r p n)
    (right : HistoryOracle.LiveFan u a b) (pos : atNode r p .dupPos = atNode u a .dupPos)
    (neg : atNode r n .dupNeg = atNode u b .dupNeg) :
    Read t r p n xs table ↔ Read t u a b xs table :=
  ⟨fun h => transfer h base right pos neg,fun h => transfer h base.symm left pos.symm neg.symm⟩

private def movingOwner : SocketCausality.Tree → Option Addr
  | .input _ => none
  | .output action _ pos neg =>
    match action.positive with
    | .dupPos => movingOwner pos
    | .lam => match neg with
      | .input (.fork owner _) => some owner
      | _ => none
    | _ => none

private theorem movingOwner_follow (x : SocketCausality.Tree) (chain) :
    movingOwner (ForkChildWindow.follow x chain) = movingOwner x := by
  induction chain with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨b,parent⟩ := head
    exact ih

/-- The two original lambda owners are recovered from the trees. Matching the
    compiler groups against the actual port groups then determines both arm
    lists, even if two proposals use different input handles or chains. -/
theorem agreement (a : Read t r p n xs one) (b : Read t r p n ys two) : one = two := by
  obtain ⟨d,l,rfl⟩ := value a
  obtain ⟨e,h,rfl⟩ := value b
  have positive := congrArg movingOwner (Option.some.inj (l.positive.symm.trans h.positive))
  simp only [Proposal.positive,movingOwner_follow] at positive
  have outer : d.outer.origin.owner = e.outer.origin.owner := Option.some.inj positive
  have neg := Option.some.inj (l.negative.symm.trans h.negative)
  have inner : d.inner.origin.owner = e.inner.origin.owner := by
    exact (SocketCausality.Object.fork.inj (SocketCausality.Tree.input.inj neg)).1
  have row (i : Bool) : arm d.outer.origin i = arm e.outer.origin i := by
    have r := (l.ports i).1
    rw [outer] at r
    exact Option.some.inj (r.symm.trans (h.ports i).1)
  have col (j : Bool) : arm d.inner.origin j = arm e.inner.origin j := by
    have c := (l.ports j).2
    rw [inner] at c
    exact Option.some.inj (c.symm.trans (h.ports j).2)
  funext i j
  simp only [cells,row,col,wire,useMark,leafMark,lambdaMark,outer,inner]

end S8S10.PortOrigin.GroupedForkRead
