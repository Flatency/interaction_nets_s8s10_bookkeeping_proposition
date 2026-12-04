import S8S10.NativeFanSemanticCorrespondence

namespace S8S10.PortOrigin.NativeFanCrossing

open Lamping Compiler
open CompiledForks (Origin rootLookup)
open BinderUsePartition (Tree layout)
open FrozenHeadBeta (source afterBeta rotationEvent betaEvent)
open Source (Addr subtermAt)
open CompilerForkPath (arm)
open LampingProjection (encode)
open LampingBindingCursor (LexicalLoop)
open FiniteSourceHistory (initial step)

private theorem lambda_root (A : Placement) (path : Addr) (sink : Endpoint) (s : Builder) (b : Term)
    (many : 2 ≤ (lexicalSites 0 b).length) :
    let out := (emit A path sink s (.lam b)).1
    ∃ n d, CompiledForks.lookup A n path sink s (.lam b) = some d ∧ d.owner = [] ∧ d.body = b ∧
      (n,Tag.dupNeg) ∈ out.nodes ∧ (.port s.next 1,Endpoint.port n 0) ∈ out.wires ∧
      ((out.nodes.map Prod.fst).Nodup → (n,Tag.dupNeg) ∉ s.nodes) := by
  let st := (s.cell .lam).link sink (.port s.next 0)
  let body := emit A (path ++ [.body]) (.port s.next 2) st b
  let xs := useLocations A (path ++ [.body]) (.port s.next 2) st 0 b
  let out := bindTree body.1 (.port s.next 1) (binderSinks body.2)
  have length : xs.length = (lexicalSites 0 b).length := by
    simpa only [List.length_map] using congrArg List.length (location_paths b A (path ++ [.body]) (.port s.next 2) st 0)
  have eq : xs.map Prod.snd = binderSinks body.2 := binder_locations ..
  have built := BinderUsePartition.build_layout Prod.snd body.1 (.port s.next 1) xs
  have alloc := BinderUsePartition.allocated_eq Prod.snd body.1 (.port s.next 1) xs
  rw [eq] at built alloc
  have leaves := (BinderUsePartition.layout_spec body.1.next xs).1
  cases tr : layout body.1.next xs with
  | leaf x => rw [tr] at leaves; change [x] = xs at leaves; rw [← length,← leaves] at many; contradiction
  | erase j => rw [tr] at leaves; change [] = xs at leaves; rw [← length,← leaves] at many; contradiction
  | fork j l r =>
    rw [tr] at built alloc
    have node : (j,Tag.dupNeg) ∈ (Tree.fork j l r).nodes := by simp [Tree.nodes]
    have born : (j,Tag.dupNeg) ∈ BinderUsePartition.allocated body.1 out := alloc ▸ node
    refine ⟨j,⟨[],b,xs,l,r⟩,?_,rfl,rfl,?_,?_,?_⟩
    · rw [CompiledForks.lookup]
      change (if (j,Tag.dupNeg) ∈ BinderUsePartition.allocated body.1 out then _ else _) = _
      rw [if_pos born]
      change ((layout body.1.next xs).find j).map _ = _
      simp [tr,Tree.find]
      rfl
    · change (j,Tag.dupNeg) ∈ out.nodes
      rw [built.2.1]
      exact List.mem_append_left _ node
    · change _ ∈ out.wires
      rw [built.2.2]
      simp [Tree.wires]
    · intro nd old
      change (out.nodes.map Prod.fst).Nodup at nd
      rw [built.2.1,List.map_append] at nd
      have ext := CompiledForks.emit_extends A (path ++ [.body]) (.port s.next 2) st b
      have before : (j,Tag.dupNeg) ∈ body.1.nodes := ext.nodes (List.mem_cons_of_mem _ old)
      exact (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem (f := Prod.fst) node)
        _ (List.mem_map_of_mem (f := Prod.fst) before) rfl

private theorem lambda_input (A : Placement) (path : Addr) (sink : Endpoint) (s : Builder) (b : Term) :
    let out := (emit A path sink s (.lam b)).1
    (s.next,Tag.lam) ∈ out.nodes ∧ (sink,Endpoint.port s.next 0) ∈ out.wires := by
  let st := (s.cell .lam).link sink (.port s.next 0)
  let body := emit A (path ++ [.body]) (.port s.next 2) st b
  have first := CompiledForks.emit_extends A (path ++ [.body]) (.port s.next 2) st b
  have last := CompiledForks.bind_extends body.1 (.port s.next 1) (binderSinks body.2)
  exact ⟨last.nodes (first.nodes (.head _)),last.wires (first.wires (.head _))⟩

private structure Layout (b c : Term) (p n m : Nat) (d e : Origin) : Prop where
  outerFork : rootLookup allLAPP (source b (.lam c)) n = some d
  innerFork : rootLookup allLAPP (source b (.lam c)) m = some e
  outerOwner : d.owner = [.fn]
  innerOwner : e.owner = [.arg]
  outerBody : d.body = b
  innerBody : e.body = c
  different : m ≠ n
  object : (p,Tag.lam) ∈ (FrozenHeadBeta.initial b (.lam c)).net.nodes
  outerNode : (n,Tag.dupNeg) ∈ (FrozenHeadBeta.initial b (.lam c)).net.nodes
  innerNode : (m,Tag.dupNeg) ∈ (FrozenHeadBeta.initial b (.lam c)).net.nodes
  headLambda : (2,Tag.lam) ∈ (FrozenHeadBeta.initial b (.lam c)).net.nodes
  headWire : (FrozenHeadBeta.initial b (.lam c)).net.HasWire (.port 1 2) (.port 2 0)
  operand : (FrozenHeadBeta.initial b (.lam c)).net.HasWire (.port 1 1) (.port p 0)
  outerWire : (FrozenHeadBeta.initial b (.lam c)).net.HasWire (.port 2 1) (.port n 0)
  innerWire : (FrozenHeadBeta.initial b (.lam c)).net.HasWire (.port p 1) (.port m 0)

private theorem layout_exists (ct : (source b (.lam c)).Closed) (left : 2 ≤ (lexicalSites 0 b).length)
    (right : 2 ≤ (lexicalSites 0 c).length) : ∃ p n m d e, Layout b c p n m d e := by
  let start : Builder := ⟨2,[(1,.lapp),(0,.nfrcNeg)],[(.port 0 0,.port 1 0),(.pin 0,.port 0 1)]⟩
  let mid := (emit allLAPP [.fn] (.port 1 2) start (.lam b)).1
  let out := (emit allLAPP [.arg] (.port 1 1) mid (.lam c)).1
  obtain ⟨n,d,h1,at1,shape1,old,wire1,_⟩ := lambda_root allLAPP [.fn] (.port 1 2) start b left
  obtain ⟨m,e,h2,at2,shape2,res,wire2,fresh⟩ := lambda_root allLAPP [.arg] (.port 1 1) mid c right
  have nd := (FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed allLAPP _ ct)).nodes
  change (out.nodes.reverse.map Prod.fst).Nodup at nd
  have absent : (m,Tag.dupNeg) ∉ mid.nodes := fresh (((List.reverse_perm out.nodes).map Prod.fst).nodup_iff.mp nd)
  let d' := {d with owner := .fn :: d.owner}
  let e' := {e with owner := .arg :: e.owner}
  have lhs : rootLookup allLAPP (source b (.lam c)) n = some d' := by
    unfold rootLookup source
    rw [CompiledForks.lookup]
    change (if (n,Tag.dupNeg) ∈ mid.nodes then _ else _) = _
    rw [if_pos old]
    change (CompiledForks.lookup allLAPP n [.fn] (.port 1 2) start (.lam b)).map _ = _
    rw [h1]; rfl
  have rhs : rootLookup allLAPP (source b (.lam c)) m = some e' := by
    unfold rootLookup source
    rw [CompiledForks.lookup]
    change (if (m,Tag.dupNeg) ∈ mid.nodes then _ else _) = _
    rw [if_neg absent]
    change (CompiledForks.lookup allLAPP m [.arg] (.port 1 1) mid (.lam c)).map _ = _
    rw [h2]; rfl
  have parent := lambda_input allLAPP [.fn] (.port 1 2) start b
  have child := lambda_input allLAPP [.arg] (.port 1 1) mid c
  have kept := CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) mid (.lam c)
  refine ⟨mid.next,n,m,d',e',lhs,rhs,by simp [d',at1],by simp [e',at2],shape1,shape2,
    fun eq => absent (eq ▸ old),List.mem_reverse.mpr child.1,List.mem_reverse.mpr (kept.nodes old),
    List.mem_reverse.mpr res,List.mem_reverse.mpr (kept.nodes parent.1),.inl (List.mem_reverse.mpr (kept.wires parent.2)),
    .inl (List.mem_reverse.mpr child.2),.inl (List.mem_reverse.mpr (kept.wires wire1)),.inl (List.mem_reverse.mpr wire2)⟩

private theorem after_beta (ct : (source b (.lam c)).Closed) (lay : Layout b c p n m d e) :
    let s := afterBeta b (.lam c)
    ActiveAt nativeSignature s.net p n .lam .dupNeg ∧ (m,Tag.dupNeg) ∈ s.net.nodes ∧
      s.net.HasWire (.port p 1) (.port m 0) := by
  let x := Term.lam c
  let src := FrozenHeadBeta.initial b x
  have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed allLAPP _ ct)
  have demand := FrozenHeadBeta.rotation_active b x
  have sites {q : Nat} (node : (q,Tag.dupNeg) ∈ src.net.nodes) : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 := by
    refine ⟨?_,?_,?_⟩
    · rintro rfl; cases reg.tag_eq node demand.2.2.1
    · rintro rfl; cases reg.tag_eq node demand.2.1
    · rintro rfl; cases reg.tag_eq node lay.headLambda
  obtain ⟨n0,n1,n2⟩ := sites lay.outerNode
  obtain ⟨m0,m1,m2⟩ := sites lay.innerNode
  have p0 : p ≠ 0 := by rintro rfl; cases reg.tag_eq lay.object demand.2.2.1
  have p1 : p ≠ 1 := by rintro rfl; cases reg.tag_eq lay.object demand.2.1
  have p2 : p ≠ 2 := by rintro rfl; cases unique_mate reg.unique lay.operand.symm lay.headWire.symm
  have different : p ≠ n := by rintro rfl; cases reg.tag_eq lay.object lay.outerNode
  have kept {q tag} (mem : (q,tag) ∈ src.net.nodes) (zero : q ≠ 0) (one : q ≠ 1) (two : q ≠ 2) :
      (q,tag) ∈ (afterBeta b x).net.nodes := by
    have fresh : q < FrozenHeadBeta.base b x := src.net.lt_nextId_of_mem mem
    exact contract_retains_node (contract_retains_node mem one zero) two (by omega)
  refine ⟨⟨different,kept lay.object p0 p1 p2,kept lay.outerNode n0 n1 n2,rfl,rfl,?_⟩,kept lay.innerNode m0 m1 m2,?_⟩
  · apply (FrozenHeadWires.wire_iff ct ..).mpr
    refine ⟨fun eq => different (Endpoint.port.inj eq).1,?_⟩
    intro col arg mono
    have a := WireObservation.Monochrome.across mono lay.operand
    have b := WireObservation.Monochrome.across mono lay.outerWire
    simp [FrozenHeadWires.pull,p0,p1,p2,n0,n1,n2] at a b
    exact a.symm.trans b
  · apply (FrozenHeadWires.wire_iff ct ..).mpr
    refine ⟨by simp,?_⟩
    intro col arg mono
    simpa [FrozenHeadWires.pull,p0,p1,p2,m0,m1,m2] using WireObservation.Monochrome.across mono lay.innerWire

private theorem binder_contact {g : Net Tag} (reg : FanNativeWires.Regular g)
    (active : ActiveAt nativeSignature g p n .lam .dupNeg) (inner : (m,Tag.dupNeg) ∈ g.nodes) (distinct : m ≠ n)
    (binder : g.HasWire (.port p 1) (.port m 0)) :
    ActiveAt nativeSignature (contract nativeSignature g p n .lam .dupNeg IdentityNativeMeeting.nativePatch)
      (g.nextId+2) m .dupPos .dupNeg := by
  have pm : m ≠ p := by rintro rfl; cases reg.tag_eq inner active.2.1
  have old : m < g.nextId := g.lt_nextId_of_mem inner
  have born : (g.nextId+2,Tag.dupPos) ∈ (contract nativeSignature g p n .lam .dupNeg IdentityNativeMeeting.nativePatch).nodes :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(2,Tag.dupPos),by decide,rfl⟩)
  refine ⟨by omega,born,contract_retains_node inner pm distinct,rfl,rfl,?_⟩
  apply (FanNativeWires.wire_iff reg active (.inr rfl) (IdentityNativeMeeting.native_patch false) _ _).mpr
  exact .inl ⟨_,_,binder,by simp [FanNativeWires.route],by simp [FanNativeWires.route,pm,distinct]⟩

/-- The three literal frames ending in the binder-output meeting with an
original negative fan. Each compiler fork has its own source and two arms. -/
structure Meeting (b c : Term) (o : Oracle) where
  operand : Nat
  outerId : Nat
  innerId : Nat
  outer : Origin
  inner : Origin
  born : Frame
  state : RefState
  prefixRun : Schedule.Trace (RefFire o) [rotationEvent b (.lam c),betaEvent b (.lam c),born] (FrozenHeadBeta.initial b (.lam c)) state
  object : born.positiveId = operand
  request : born.negativeId = outerId
  parent : born.action = actionOf .lam .dupNeg false
  outerFork : rootLookup allLAPP (source b (.lam c)) outerId = some outer
  innerFork : rootLookup allLAPP (source b (.lam c)) innerId = some inner
  outerOwner : outer.owner = [.fn]
  innerOwner : inner.owner = [.arg]
  outerBody : outer.body = b
  innerBody : inner.body = c
  innerOld : innerId < born.before.nextId
  live : HistoryOracle.LiveFan state (born.before.nextId+2) innerId

theorem meeting (o : Oracle) (ct : (source b (.lam c)).Closed) (rows : 2 ≤ (lexicalSites 0 b).length)
    (cols : 2 ≤ (lexicalSites 0 c).length) : Nonempty (Meeting b c o) := by
  obtain ⟨p,n,m,d,e,lay⟩ := layout_exists ct rows cols
  obtain ⟨active,inner,wire⟩ := after_beta ct lay
  have pre := (FrozenHeadBeta.trace o ct).1
  have regular := FanNativeWires.Regular.of_wellFormed (reference_compiled_wellFormed ct pre.steps)
  have copy := @RefFire.fire o (afterBeta b (.lam c)) p n .lam .dupNeg _ active (IdentityNativeMeeting.native_patch _)
  have contact := binder_contact regular active inner lay.different wire
  exact ⟨⟨p,n,m,d,e,_,_,pre.append (.cons copy .nil),rfl,rfl,rfl,lay.outerFork,lay.innerFork,
    lay.outerOwner,lay.innerOwner,lay.outerBody,lay.innerBody,(afterBeta b (.lam c)).net.lt_nextId_of_mem inner,contact⟩⟩

/-- Test the actual variable-to-binder loop for every pair of physical
source uses offered at the arriving fronts. -/
noncomputable def graphRows {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    (g : Graph.Net AG.signature N B W) (root : B) (d e : Origin) (i j : Bool) : Option (List (Addr × Addr)) := by
  classical
  exact some ((SourceEventCells.pairs (arm d i) (arm e j)).filter (fun (v,w) =>
    decide (∃ es, LexicalLoop g root (v ++ .body :: w) v es)))

/-- The same first source beta witnesses the complete Cartesian product
of copies and inner uses on a reachable AG graph. Its four nonempty
cells force COMM at the actual newborn-to-original native contact. -/
theorem Meeting.graph (ct : (source b (.lam c)).Closed) (m : Meeting b c o) :
    ∃ (s : Development.Marked) (g : AG.ActualNet (AG.Boundary (encode (source b (.lam c))))) (ss : List AG.Schema),
      step (initial (source b (.lam c))) [] = some s ∧ LampingProjection.FirstExposure (encode (source b (.lam c))) [] g ss ∧
      AG.GraphTrace (AG.ActualNet.initial (encode (source b (.lam c)))) g ss ∧
      (∀ i j v, v ∈ arm m.outer i → ∀ w, w ∈ arm m.inner j → ∀ a,
        (∃ es, LexicalLoop g.net (.inl ()) (v ++ .body :: w) a es) ↔ a = v) ∧
      (∀ i j, graphRows g.net (.inl ()) m.outer m.inner i j = some (SourceEventCells.pairs (arm m.outer i) (arm m.inner j))) ∧
      BindingChoice.select (graphRows g.net (.inl ()) m.outer m.inner) = some false ∧
      ∀ bit, PreservesBinding (BindingChoice.binding (graphRows g.net (.inl ()) m.outer m.inner)) bit ↔ bit = false := by
  classical
  have redex : subtermAt (source b (.lam c)) [] = some (.app (.lam m.outer.body) (.lam c)) := by rw [m.outerBody]; rfl
  obtain ⟨s,fire,cells,choice⟩ := CompiledForkCells.nested_forks (cut := []) (owner := []) m.outerFork m.innerFork
    m.outerOwner m.innerOwner redex
  obtain ⟨g,ss,expose,trace,match_⟩ := LampingProjection.realize_first ct fire
  have bound (i j : Bool) {v w} (left : v ∈ arm m.outer i) (right : w ∈ arm m.inner j) :
      Source.binderAt s.erase (v ++ .body :: w) = some v := by
    have all : (SourceEventCells.pairs (arm m.outer i) (arm m.inner j)).filter
        (fun (v,w) => Source.binderAt s.erase (v ++ .body :: w) == some v) =
        SourceEventCells.pairs (arm m.outer i) (arm m.inner j) := by simpa [SourceEventCells.nestedProbe] using cells i j
    have mem := SourceEventCells.mem_pairs.mpr ⟨left,right⟩
    have tested : (v,w) ∈ (SourceEventCells.pairs (arm m.outer i) (arm m.inner j)).filter
        (fun (u,z) => Source.binderAt s.erase (u ++ .body :: z) == some u) := all.symm ▸ mem
    have check := (List.mem_filter.mp tested).2
    exact beq_iff_eq.mp check
  have loops (i j : Bool) {v w} (left : v ∈ arm m.outer i) (right : w ∈ arm m.inner j) (a : Addr) :
      (∃ es, LexicalLoop g.net (.inl ()) (v ++ .body :: w) a es) ↔ a = v := by
    rw [← LampingBindingCursor.binding_iff match_,bound i j left right]
    simp [eq_comm]
  have full (i j : Bool) : graphRows g.net (.inl ()) m.outer m.inner i j =
      some (SourceEventCells.pairs (arm m.outer i) (arm m.inner j)) := by
    unfold graphRows
    apply congrArg some
    apply List.filter_eq_self.mpr
    rintro ⟨v,w⟩ mem
    obtain ⟨left,right⟩ := SourceEventCells.mem_pairs.mp mem
    exact decide_eq_true_iff.mpr ((loops i j left right v).mpr rfl)
  have same : graphRows g.net (.inl ()) m.outer m.inner = SourceEventCells.nestedProbe s [] [] (arm m.outer) (arm m.inner) := by
    funext i j
    exact (full i j).trans (cells i j).symm
  have selected : BindingChoice.select (graphRows g.net (.inl ()) m.outer m.inner) = some false := same ▸ choice
  exact ⟨s,g,ss,fire,expose,trace,fun i j _ hv _ hw a => loops i j hv hw a,full,selected,
    ((BindingChoice.select_eq_some_iff ..).mp selected).2⟩

private instance (r : RefState) (p n : Nat) : Decidable (HistoryOracle.LiveFan r p n) := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  infer_instance

private def sameFrame (f q : Frame) : Bool :=
  f.positiveId == q.positiveId && f.negativeId == q.negativeId && f.action == q.action &&
    f.before.nodes == q.before.nodes && f.before.wires == q.before.wires

private def headBirth (r : RefState) (p n : Nat) : Option (Term × Term × Frame) := do
  guard (decide (HistoryOracle.LiveFan r p n))
  let .app (.lam b) (.lam c) ← r.source? | none
  let [f,beta,rotation] := r.past | none
  guard (sameFrame beta (betaEvent b (.lam c)) && sameFrame rotation (rotationEvent b (.lam c)))
  guard (f.action == actionOf .lam .dupNeg false && p == f.before.nextId+2)
  return (b,c,f)

private theorem headBirth_eq (src : r.source? = some (source b (.lam c)))
    (pre : Schedule.Trace (RefFire o) [rotationEvent b (.lam c),betaEvent b (.lam c),f] (FrozenHeadBeta.initial b (.lam c)) r)
    (live : HistoryOracle.LiveFan r (f.before.nextId+2) n) (act : f.action = actionOf .lam .dupNeg false) :
    headBirth r (f.before.nextId+2) n = some (b,c,f) := by
  have past : r.past = [f,betaEvent b (.lam c),rotationEvent b (.lam c)] := by
    simpa [FrozenHeadBeta.initial,refInit] using FixedReference.past_of_trace pre
  simp [headBirth,src,source,live,past,sameFrame,act,guard]

/-- Read a head binder contact directly from its graph and three logged
frames. The two source forks are recovered from the saved input graph.
The positive branch order comes from the concrete producing RHS. -/
def read (r : RefState) (p n : Nat) (i j : Bool) : Option (List (Addr × Addr)) := do
  let (b,c,f) ← headBirth r p n
  guard (n < f.before.nextId)
  let d ← SourcePlacementRecovery.fork? r f.negativeId
  let e ← SourcePlacementRecovery.fork? r n
  guard (d.owner == [.fn] && e.owner == [.arg])
  let s ← step (initial (source b (.lam c))) []
  let rhs ← nativeRhs false f.action.positive f.action.negative
  let .front 0 order ← GroupedRequestOrigins.route rhs false f.action.positive (p - f.before.nextId) | none
  SourceEventCells.nestedProbe s [] [] (arm d) (arm e) (order.get i) j

private theorem read_cells (ct : (source b (.lam c)).Closed) (m : Meeting b c o) (fire : step (initial (source b (.lam c))) [] = some s) :
    read m.state (m.born.before.nextId+2) m.innerId = SourceEventCells.nestedProbe s [] [] (arm m.outer) (arm m.inner) := by
  have birth := headBirth_eq (RefState.source_of_steps ct m.prefixRun.steps) m.prefixRun m.live m.parent
  have rows := (SourcePlacementRecovery.fork_of_steps ct m.prefixRun.steps m.outerId).trans m.outerFork
  have cols := (SourcePlacementRecovery.fork_of_steps ct m.prefixRun.steps m.innerId).trans m.innerFork
  funext i j
  have pos : (actionOf .lam .dupNeg false).positive = .lam := rfl
  simp [read,birth,m.innerOld,m.request,rows,cols,m.outerOwner,m.innerOwner,guard,fire,m.parent,pos]
  cases i <;> rfl

/-- The executable native reading and the graph loop test give the same
ordered witnesses in all four cells, including repeated/grouped uses. -/
theorem Meeting.read_graph (ct : (source b (.lam c)).Closed) (m : Meeting b c o) :
    ∃ (g : AG.ActualNet (AG.Boundary (encode (source b (.lam c))))) (ss : List AG.Schema),
      LampingProjection.FirstExposure (encode (source b (.lam c))) [] g ss ∧
      AG.GraphTrace (AG.ActualNet.initial (encode (source b (.lam c)))) g ss ∧
      read m.state (m.born.before.nextId+2) m.innerId = graphRows g.net (.inl ()) m.outer m.inner ∧
      BindingChoice.select (read m.state (m.born.before.nextId+2) m.innerId) = some false := by
  obtain ⟨s,g,ss,fire,expose,trace,_,rows,pick,_⟩ := m.graph ct
  have redex : subtermAt (source b (.lam c)) [] = some (.app (.lam m.outer.body) (.lam c)) := by rw [m.outerBody]; rfl
  obtain ⟨u,fired,table,_⟩ := CompiledForkCells.nested_forks (cut := []) (owner := []) m.outerFork m.innerFork
    m.outerOwner m.innerOwner redex
  cases Option.some.inj (fired.symm.trans fire)
  have eq : read m.state (m.born.before.nextId+2) m.innerId = graphRows g.net (.inl ()) m.outer m.inner := by
    rw [read_cells ct m fired]
    funext i j
    exact (table i j).trans (rows i j).symm
  exact ⟨g,ss,expose,trace,eq,eq ▸ pick⟩

/-- At the two fronts of the very same copied identity, read both sockets
of the producing patch using the saved compiler fork and input term. -/
def identityRead (r : RefState) (p n : Nat) (i j : Bool) : Option (List SourceWindowBinding.Wire) := do
  let (_,c,f) ← headBirth r p n
  guard (c == .var 0 && n == f.before.nextId+3)
  let d ← SourcePlacementRecovery.fork? r f.negativeId
  guard (d.owner == [.fn])
  ForkSocketRead.table r f p n [] d [[]] (IdentityForkSourceTable.refs [] d 0) i j

def oracle (fallback : Oracle) : Oracle := fun r p n =>
  ((BindingChoice.select (read r p n)).orElse (fun _ => BindingChoice.select (identityRead r p n))).getD (fallback r p n)

theorem fourth_step (fallback : Oracle) (ct : (source b (.lam c)).Closed) (rows : 2 ≤ (lexicalSites 0 b).length)
    (cols : 2 ≤ (lexicalSites 0 c).length) :
    ∃ (m : Meeting b c (oracle fallback)) (f : Frame) (z : RefState),
      Schedule.Trace (RefFire (oracle fallback)) [rotationEvent b (.lam c),betaEvent b (.lam c),m.born,f]
        (FrozenHeadBeta.initial b (.lam c)) z ∧ f.positiveId = m.born.before.nextId+2 ∧ f.negativeId = m.innerId ∧
      f.action = actionOf .dupPos .dupNeg false := by
  obtain ⟨m⟩ := meeting (oracle fallback) ct rows cols
  obtain ⟨_,_,_,_,_,picked⟩ := m.read_graph ct
  have bit : oracle fallback m.state (m.born.before.nextId+2) m.innerId = false := by simp [oracle,picked]
  obtain ⟨rhs,patch⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl false)
  let edge := @RefFire.fire (oracle fallback) m.state (m.born.before.nextId+2) m.innerId .dupPos .dupNeg rhs m.live (bit ▸ patch)
  exact ⟨m,_,_,m.prefixRun.append (.cons edge .nil),rfl,rfl,congrArg (actionOf .dupPos .dupNeg) bit⟩

open NativeFanSemanticCorrespondence (HeadMeeting headTerm identityTerm)

/-- This same raw reader selects ANN at the two fronts of the identity.
The preceding branch that tests an original inner fork has no cell there. -/
theorem identity_answer (ct : (headTerm b).Closed) (m : HeadMeeting b o) :
    let p := m.born.before.nextId+2
    let n := m.born.before.nextId+3
    (∀ i j, read m.state p n i j = none) ∧
      BindingChoice.select (identityRead m.state p n) = some true := by
  have src := RefState.source_of_steps ct m.prefixRun.steps
  have birth := headBirth_eq (c := .var 0) src m.prefixRun m.live m.parent
  have recov := (SourcePlacementRecovery.fork_of_steps ct m.prefixRun.steps m.request).trans m.sourceFork
  have fresh : ¬m.born.before.nextId + 3 < m.born.before.nextId := by omega
  refine ⟨fun i j => by simp [read,birth,fresh,guard],?_⟩
  have eq : identityRead m.state (m.born.before.nextId+2) (m.born.before.nextId+3) =
      IdentityForkSourceTable.defaultTable m.state [] m.origin := by
    funext i j
    simp [identityRead,birth,m.splitter,recov,m.sourceOwner,guard,ForkSocketRead.table,
      (ForkSocketRead.ports_layout m.origin [.arg] i).1,(ForkSocketRead.ports_layout m.origin [.arg] j).2]
    rfl
  rw [eq]
  have redex : subtermAt (headTerm b) [] = some (.app (.lam m.origin.body) identityTerm) := by rw [m.sourceBody]; rfl
  exact IdentityForkSourceTable.default_select ct m.prefixRun.steps m.sourceFork m.sourceOwner redex

theorem fourth_ann (fallback : Oracle) (ct : (headTerm b).Closed) (rows : 2 ≤ (lexicalSites 0 b).length) :
    ∃ (m : HeadMeeting b (oracle fallback)) (f : Frame) (z : RefState),
      Schedule.Trace (RefFire (oracle fallback)) [rotationEvent b identityTerm,betaEvent b identityTerm,m.born,f]
        (FrozenHeadBeta.initial b identityTerm) z ∧ f.positiveId = m.born.before.nextId+2 ∧ f.negativeId = m.born.before.nextId+3 ∧
      f.action = actionOf .dupPos .dupNeg true := by
  obtain ⟨m⟩ := NativeFanSemanticCorrespondence.head_meeting (oracle fallback) ct rows
  obtain ⟨empty,picked⟩ := identity_answer ct m
  have rejected : BindingChoice.select (read m.state (m.born.before.nextId+2) (m.born.before.nextId+3)) = none := by
    simp [BindingChoice.select,empty]
  have bit : oracle fallback m.state (m.born.before.nextId+2) (m.born.before.nextId+3) = true := by
    simp [oracle,rejected,picked]
  obtain ⟨rhs,patch⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl true)
  let edge := @RefFire.fire (oracle fallback) m.state (m.born.before.nextId+2) (m.born.before.nextId+3)
    .dupPos .dupNeg rhs m.live (bit ▸ patch)
  exact ⟨m,_,_,m.prefixRun.append (.cons edge .nil),rfl,rfl,congrArg (actionOf .dupPos .dupNeg) bit⟩

end S8S10.PortOrigin.NativeFanCrossing
