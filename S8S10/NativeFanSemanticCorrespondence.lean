import S8S10.FrozenBetaSimulation
import S8S10.IdentityForkOracle
import S8S10.IdentityForkPhysicalPorts
import S8S10.FirstForkCertificate
import S8S10.HistoricalPortReports
import S8S10.BilateralPortAncestry
import S8S10.NativeFanOriginAddress
import Lamping.Lamping.BackwardPathDeterminism

namespace S8S10.PortOrigin.NativeFanSemanticCorrespondence

open Lamping
open Compiler
open CompiledForks (Origin rootLookup)
open Compiler.BinderUsePartition (Tree layout)
open FrozenHeadBeta (source afterBeta rotationEvent betaEvent)
open Source (Addr subtermAt binderAt)
open CompilerForkPath (arm)
open FiniteSourceHistory (step initial)
open LampingProjection (encode)
open LampingBindingCursor (LexicalLoop)

/-- The physical arm of the binding fan constrains the copy of the binder.
The other arm constrains the copied variable. Both coordinates come from the
compiler's lists of uses, before consulting any graph binding. -/
def ports (cut : Addr) (d : Origin) : CompletePortLamping.Ports :=
  ⟨fun i => some fun _ b => ((arm d i).map (cut ++ ·)).contains b,
   fun j => some fun v _ => ((arm d j).map (fun p => (cut ++ p) ++ [.body])).contains v⟩

private theorem originWire {id : Nat} (fork : rootLookup A t id = some d)
    (atFn : d.owner = cut ++ [.fn]) (redex : subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0))))
    (fired : step (initial t) cut = some s) (use : u ∈ arm d branch) :
    binderAt s.erase ((cut ++ u) ++ [.body]) = some (cut ++ u) := by
  obtain ⟨other,otherFire,copies⟩ := CompiledIdentityWindows.initial_fork_identity fork atFn redex
  cases Option.some.inj (otherFire.symm.trans fired)
  obtain ⟨site,member,eq⟩ := List.mem_map.mp use
  subst u
  have lam : subtermAt s.erase (cut ++ site.1) = some (.lam (.var 0)) := by
    rw [CompiledIdentityWindows.erased_subtree,copies branch site member]
    rfl
  exact Source.binderAt_of_body_index (p := []) lam rfl

/-- The literal rooted variable-to-binder loop on a graph matching the cut
tests any proposed owner, including a different copy of the same lambda. -/
theorem loop_at_use {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    {g : Graph.Net AG.signature N B W} {root : B} {id : Nat}
    (fork : rootLookup A t id = some d) (atFn : d.owner = cut ++ [.fn])
    (redex : subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0))))
    (fired : step (initial t) cut = some s) (matching : AG.Matches g root (encode s.erase))
    (use : u ∈ arm d branch) (owner : Addr) :
    (∃ es, LexicalLoop g root ((cut ++ u) ++ [.body]) owner es) ↔ owner = cut ++ u := by
  rw [← LampingBindingCursor.binding_iff matching,originWire fork atFn redex fired use]
  simp [eq_comm]

private theorem overlap {id : Nat} (fork : rootLookup A t id = some d) (i j : Bool) :
    (∃ p ∈ arm d i, p ∈ arm d j) ↔ i = j := by
  have valid := CompiledForkCells.valid_lookup fork
  constructor
  · rintro ⟨p,hi,hj⟩
    cases i <;> cases j <;> first | rfl | exact (valid.separate _ hi hj).elim | exact (valid.separate _ hj hi).elim
  · rintro rfl
    obtain ⟨p,mem⟩ := CompiledForkCells.populated valid i
    exact ⟨p,mem,mem⟩

/-- The graph itself supplies the binding in every cell. Occupancy is proved
from physical binder-tree membership and de Bruijn substitution. -/
theorem table_at_cut {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    {g : Graph.Net AG.signature N B W} {root : B} {id : Nat}
    (fork : rootLookup A t id = some d) (atFn : d.owner = cut ++ [.fn])
    (redex : subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0))))
    (fired : step (initial t) cut = some s) (matching : AG.Matches g root (encode s.erase)) :
    let table := CompletePortLamping.table s (LampingProjection.AccessBinds g root) (ports cut d)
    (∀ i j, BindingChoice.binding table i j ↔ i = j) ∧ BindingChoice.select table = some true := by
  dsimp only
  have cells (i j : Bool) : BindingChoice.binding
      (CompletePortLamping.table s (LampingProjection.AccessBinds g root) (ports cut d)) i j ↔ i = j := by
    rw [CompletePortLamping.occupied matching (by rfl) (by rfl),← overlap fork]
    simp only [List.contains_iff_mem,List.mem_map,LampingProjection.accessBinds_iff _ _ matching]
    constructor
    · rintro ⟨_,_,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,bound⟩
      have same := List.append_cancel_left (Option.some.inj ((originWire fork atFn redex fired hq).symm.trans bound))
      exact ⟨p,hp,same ▸ hq⟩
    · rintro ⟨p,hp,hq⟩
      exact ⟨_,_,⟨p,hp,rfl⟩,⟨p,hq,rfl⟩,originWire fork atFn redex fired hq⟩
  refine ⟨cells,BindingChoice.select_by_occupancy _ (fun _ _ => rfl) ?_⟩
  intro i j
  simpa [Patch.supports_ann] using cells i j

def identityTerm : Term := .lam (.var 0)
abbrev headTerm (b : Term) := source b identityTerm

/-- The compiler's original two incoming wires, including the actual
identifier of the head lambda's binding tree. -/
private structure InputLayout (b : Term) (pos neg : Nat) (d : Origin) : Prop where
  fork : rootLookup allLAPP (headTerm b) neg = some d
  owner : d.owner = [.fn]
  body : d.body = b
  lam : (pos,.lam) ∈ (FrozenHeadBeta.initial b identityTerm).net.nodes
  dup : (neg,.dupNeg) ∈ (FrozenHeadBeta.initial b identityTerm).net.nodes
  operand : (FrozenHeadBeta.initial b identityTerm).net.HasWire (.port 1 1) (.port pos 0)
  binder : (FrozenHeadBeta.initial b identityTerm).net.HasWire (.port 2 1) (.port neg 0)
  selfWire : (FrozenHeadBeta.initial b identityTerm).net.HasWire (.port pos 1) (.port pos 2)

private theorem input_layout (b : Term) (many : 2 ≤ (Compiler.lexicalSites 0 b).length) :
    ∃ pos neg d, InputLayout b pos neg d := by
  let st : Builder := ⟨3,[(2,.lam),(1,.lapp),(0,.nfrcNeg)],
    [(.port 1 2,.port 2 0),(.port 0 0,.port 1 0),(.pin 0,.port 0 1)]⟩
  let body := Compiler.emit allLAPP [.fn,.body] (.port 2 2) st b
  let xs := Compiler.useLocations allLAPP [.fn,.body] (.port 2 2) st 0 b
  let bound := Compiler.bindTree body.1 (.port 2 1) (Compiler.binderSinks body.2)
  have length : xs.length = (Compiler.lexicalSites 0 b).length := by
    simpa only [List.length_map] using congrArg List.length (Compiler.location_paths b allLAPP [.fn,.body] (.port 2 2) st 0)
  have eq : xs.map Prod.snd = Compiler.binderSinks body.2 := Compiler.binder_locations ..
  have built := Compiler.BinderUsePartition.build_layout Prod.snd body.1 (.port 2 1) xs
  have alloc := Compiler.BinderUsePartition.allocated_eq Prod.snd body.1 (.port 2 1) xs
  rw [eq] at built alloc
  have leaves := (Compiler.BinderUsePartition.layout_spec body.1.next xs).1
  cases tr : layout body.1.next xs with
  | leaf x => rw [tr] at leaves; change [x] = xs at leaves; rw [← length,← leaves] at many; contradiction
  | erase j => rw [tr] at leaves; change [] = xs at leaves; rw [← length,← leaves] at many; contradiction
  | fork j l r =>
    rw [tr] at built alloc
    have born : (j,Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated body.1 bound := by
      rw [alloc]; simp [Tree.nodes]
    have member : (j,Tag.dupNeg) ∈ bound.nodes := by
      rw [built.2.1]; simp [Tree.nodes]
    have wire : (Endpoint.port 2 1,.port j 0) ∈ bound.wires := by
      rw [built.2.2]; simp [Tree.wires]
    let d : Origin := ⟨[.fn],b,xs,l,r⟩
    have named : rootLookup allLAPP (headTerm b) j = some d := by
      unfold rootLookup headTerm source
      rw [CompiledForks.lookup]
      change (if (j,Tag.dupNeg) ∈ bound.nodes then _ else _) = some d
      rw [if_pos member,CompiledForks.lookup]
      change (if (j,Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated body.1 bound then _ else _ : Option Origin).map _ = some d
      rw [if_pos born]
      change (((layout body.1.next xs).find j).map _).map _ = some d
      rw [tr]
      simp [Tree.find,d]
      rfl
    let g := (FrozenHeadBeta.initial b identityTerm).net
    have nodes : g.nodes = ((bound.next,Tag.lam) :: bound.nodes).reverse := rfl
    have wires : g.wires = ((Endpoint.port bound.next 1,.port bound.next 2) ::
        (.port 1 1,.port bound.next 0) :: bound.wires).reverse := rfl
    refine ⟨bound.next,j,d,named,rfl,rfl,?_,?_,?_,?_,?_⟩
    · rw [nodes]; simp
    · rw [nodes]; exact List.mem_reverse.mpr (.tail _ member)
    · exact .inl (wires ▸ List.mem_reverse.mpr (.tail _ (.head _)))
    · exact .inl (wires ▸ List.mem_reverse.mpr (.tail _ (.tail _ wire)))
    · exact .inl (wires ▸ List.mem_reverse.mpr (.head _))

private theorem head_contact {b : Term} (ct : (headTerm b).Closed) (lay : InputLayout b pos neg d) :
    ActiveAt nativeSignature (afterBeta b identityTerm).net pos neg .lam .dupNeg ∧
      (afterBeta b identityTerm).net.HasWire (.port pos 1) (.port pos 2) := by
  let src := FrozenHeadBeta.initial b identityTerm
  have wf := compileRoot_wellFormed allLAPP _ ct
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have rot := FrozenHeadBeta.rotation_active b identityTerm
  have beforeFn : (2, Tag.lam) ∈ src.net.nodes ∧ src.net.HasWire (.port 1 2) (.port 2 0) := by
    let st : Builder := ⟨3,[(2,.lam),(1,.lapp),(0,.nfrcNeg)],
      [(.port 1 2,.port 2 0),(.port 0 0,.port 1 0),(.pin 0,.port 0 1)]⟩
    let body := Compiler.emit allLAPP [.fn,.body] (.port 2 2) st b
    let middle := Compiler.bindTree body.1 (.port 2 1) (Compiler.binderSinks body.2)
    have first := CompiledForks.emit_extends allLAPP [.fn,.body] (.port 2 2) st b
    have second := CompiledForks.bind_extends body.1 (.port 2 1) (Compiler.binderSinks body.2)
    have third := CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) middle identityTerm
    exact ⟨List.mem_reverse.mpr (third.nodes (second.nodes (first.nodes (.head _)))),
      .inl (List.mem_reverse.mpr (third.wires (second.wires (first.wires (.head _)))))⟩
  have p0 : pos ≠ 0 := by rintro rfl; cases reg.tag_eq lay.lam rot.2.2.1
  have p1 : pos ≠ 1 := by rintro rfl; cases reg.tag_eq lay.lam rot.2.1
  have p2 : pos ≠ 2 := by
    rintro rfl
    cases unique_mate reg.unique lay.operand.symm beforeFn.2.symm
  have n0 : neg ≠ 0 := by rintro rfl; cases reg.tag_eq lay.dup rot.2.2.1
  have n1 : neg ≠ 1 := by rintro rfl; cases reg.tag_eq lay.dup rot.2.1
  have n2 : neg ≠ 2 := by rintro rfl; cases reg.tag_eq lay.dup beforeFn.1
  have diff : pos ≠ neg := by rintro rfl; cases reg.tag_eq lay.lam lay.dup
  have kept {k tag} (mem : (k,tag) ∈ src.net.nodes) (zero : k ≠ 0) (one : k ≠ 1) (two : k ≠ 2) :
      (k,tag) ∈ (afterBeta b identityTerm).net.nodes := by
    have fresh : k < FrozenHeadBeta.base b identityTerm := src.net.lt_nextId_of_mem mem
    exact contract_retains_node (contract_retains_node mem one zero) two (by omega)
  refine ⟨⟨diff,kept lay.lam p0 p1 p2,kept lay.dup n0 n1 n2,rfl,rfl,?_⟩,?_⟩
  · apply (FrozenHeadWires.wire_iff ct ..).mpr
    refine ⟨fun eq => diff (Endpoint.port.inj eq).1,?_⟩
    intro c arg mono
    have aw := WireObservation.Monochrome.across mono lay.operand
    have bw := WireObservation.Monochrome.across mono lay.binder
    simp [FrozenHeadWires.pull,p0,p1,p2,n0,n1,n2] at aw bw
    exact aw.symm.trans bw
  · apply (FrozenHeadWires.wire_iff ct ..).mpr
    refine ⟨by simp,?_⟩
    intro c arg mono
    simpa [FrozenHeadWires.pull,p0,p1,p2] using WireObservation.Monochrome.across mono lay.selfWire

/-- The actual three-step conservative prefix and the compiler origin of
the two ordered fronts. The original shared variable may have any finite
number of uses, with arbitrary lambda terms between them. -/
structure HeadMeeting (b : Term) (o : Oracle) where
  operand : Nat
  request : Nat
  origin : Origin
  born : Frame
  state : RefState
  prefixRun : Schedule.Trace (RefFire o)
    [rotationEvent b identityTerm,betaEvent b identityTerm,born] (FrozenHeadBeta.initial b identityTerm) state
  object : born.positiveId = operand
  splitter : born.negativeId = request
  parent : born.action = actionOf .lam .dupNeg false
  sourceFork : rootLookup allLAPP (headTerm b) request = some origin
  sourceOwner : origin.owner = [.fn]
  sourceBody : origin.body = b
  live : HistoryOracle.LiveFan state (born.before.nextId+2) (born.before.nextId+3)

theorem head_meeting (o : Oracle) (ct : (headTerm b).Closed) (many : 2 ≤ (Compiler.lexicalSites 0 b).length) :
    Nonempty (HeadMeeting b o) := by
  obtain ⟨p,n,d,lay⟩ := input_layout b many
  let s := afterBeta b identityTerm
  obtain ⟨active,wire⟩ := head_contact ct lay
  have two := (FrozenHeadBeta.trace o ct).1
  have wf := reference_compiled_wellFormed ct two.steps
  have live := IdentityNativeMeeting.native_active (FanNativeWires.Regular.of_wellFormed wf) active wire
  have copy := @RefFire.fire o s p n .lam .dupNeg _ active (IdentityNativeMeeting.native_patch _)
  exact ⟨⟨p,n,d,_,_,two.append (.cons copy .nil),rfl,rfl,rfl,lay.fork,lay.owner,lay.body,live⟩⟩

/-- A single upstream execution of the *same first beta* supplies all four
answers as well as every possible wrong-binder test for this native meeting. -/
theorem HeadMeeting.graph (ct : (headTerm b).Closed) (m : HeadMeeting b o) :
    ∃ (s : Development.Marked) (g : AG.ActualNet (AG.Boundary (encode (headTerm b)))) (schemas : List AG.Schema),
      step (initial (headTerm b)) [] = some s ∧
      LampingProjection.FirstExposure (encode (headTerm b)) [] g schemas ∧
      AG.GraphTrace (AG.ActualNet.initial (encode (headTerm b))) g schemas ∧
      (∀ i u, u ∈ arm m.origin i → ∀ a, (∃ es, LexicalLoop g.net (.inl ()) (u ++ [.body]) a es) ↔ a = u) ∧
      let w := CompletePortLamping.table s (LampingProjection.AccessBinds g.net (.inl ())) (ports [] m.origin)
      (∀ i j, BindingChoice.binding w i j ↔ i = j) ∧ BindingChoice.select w = some true := by
  have redex : subtermAt (headTerm b) [] = some (.app (.lam m.origin.body) identityTerm) := by rw [m.sourceBody]; rfl
  obtain ⟨s,fire,_⟩ := CompiledIdentityWindows.initial_fork_identity (cut := []) m.sourceFork m.sourceOwner redex
  obtain ⟨g,steps,expose,trace,matching⟩ := LampingProjection.realize_first ct fire
  exact ⟨s,g,steps,fire,expose,trace,fun i u mem a => loop_at_use m.sourceFork m.sourceOwner redex fire matching mem a,
    table_at_cut m.sourceFork m.sourceOwner redex fire matching⟩

/-- Read the two particular newborn sockets through the native RHS, including
the auxiliary permutations, and compare this physical reading with the AG cut. -/
theorem HeadMeeting.socket_choice (ct : (headTerm b).Closed) (m : HeadMeeting b o) :
    ∃ (s : Development.Marked) (g : AG.ActualNet (AG.Boundary (encode (headTerm b)))) (ss : List AG.Schema),
      step (initial (headTerm b)) [] = some s ∧ LampingProjection.FirstExposure (encode (headTerm b)) [] g ss ∧
      AG.GraphTrace (AG.ActualNet.initial (encode (headTerm b))) g ss ∧
      let native := ForkSocketRead.table m.state m.born (m.born.before.nextId+2) (m.born.before.nextId+3)
        [] m.origin [[]] (IdentityForkSourceTable.refs [] m.origin 0)
      let classical := CompletePortLamping.table s (LampingProjection.AccessBinds g.net (.inl ())) (ports [] m.origin)
      BindingChoice.select native = BindingChoice.select classical ∧
      ∀ c, PreservesBinding (BindingChoice.binding native) c ↔ c = true := by
  have redex : subtermAt (headTerm b) [] = some (.app (.lam m.origin.body) identityTerm) := by rw [m.sourceBody]; rfl
  obtain ⟨s,g,ss,fire,expose,trace,_,_,choose⟩ := m.graph ct
  have selected := IdentityForkSourceTable.default_select (cut := []) ct m.prefixRun.steps m.sourceFork m.sourceOwner redex
  have reading : ForkSocketRead.table m.state m.born (m.born.before.nextId+2) (m.born.before.nextId+3) [] m.origin [[]]
      (IdentityForkSourceTable.refs [] m.origin 0) = IdentityForkSourceTable.defaultTable m.state [] m.origin := by
    funext i j
    simp only [ForkSocketRead.table,Nat.add_sub_cancel_left,(ForkSocketRead.ports_layout _ _ i).1,
      (ForkSocketRead.ports_layout _ _ j).2]
    rfl
  refine ⟨s,g,ss,fire,expose,trace,?_⟩
  dsimp only
  rw [reading,selected,choose]
  exact ⟨rfl,((BindingChoice.select_eq_some_iff ..).mp selected).2⟩

/-- The native record of an identity window contains the complete use address.
The resulting classical observation tests the owner of that very use. -/
theorem recognized_wires (ct : t.Closed) (run : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : IdentityForkRecognition.locate r p n = some (cut,d)) :
    ∃ (s : Development.Marked) (g : AG.ActualNet (AG.Boundary (encode t))) (schemas : List AG.Schema),
      step (initial t) cut = some s ∧ LampingProjection.FirstExposure (encode t) (cut.map LampingProjection.direction) g schemas ∧
      AG.GraphTrace (AG.ActualNet.initial (encode t)) g schemas ∧
      ∀ i j, ∃ ws, GroupedPhysicalObservation.table (FrontCopyReplay.decode r) t (IdentityForkSourceTable.windows cut d) p n i j = some ws ∧
        ∀ w, w ∈ ws ↔ ∃ u ∈ arm d i, u ∈ arm d j ∧
          w = IdentityGroupObservation.wire (cut ++ [.arg]) (d.owner ++ .body :: u) ∧
          ∃ es, LexicalLoop g.net (.inl ()) ((cut ++ u) ++ [.body]) (cut ++ u) es := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,fork,atFn,redex⟩ := IdentityForkRecognition.located ct run hit
  obtain ⟨s,fire,_⟩ := CompiledIdentityWindows.initial_fork_identity fork atFn redex
  obtain ⟨g,schemas,expose,trace,matching⟩ := LampingProjection.realize_first ct fire
  have idAt : subtermAt t (cut ++ [.arg]) = some identityTerm := (LampingProjection.descend redex [.arg]).trans rfl
  have physical := IdentityForkPhysicalPorts.table_eq ct run hit
  have lexical := IdentityForkSourceTable.table_eq ct run (IdentityForkSourceTable.default_extract ct run fork atFn redex)
  change IdentityForkSourceTable.defaultTable r cut d = _ at lexical
  refine ⟨s,g,schemas,fire,expose,trace,?_⟩
  intro i j
  obtain ⟨ws,read,_⟩ := CompiledIdentityBinding.source_cells fork redex i j
  refine ⟨ws,by rw [physical,lexical]; exact read,?_⟩
  intro w
  rw [IdentityGroupObservation.cell_mem idAt read]
  have group (side : Bool) (v : Addr) :
      v ∈ GroupedRequestMachine.absoluteUses d side ↔ ∃ u ∈ arm d side, v = d.owner ++ .body :: u := by
    simp only [GroupedRequestMachine.absoluteUses,arm,List.mem_map]
    constructor
    · rintro ⟨site,mem,rfl⟩
      exact ⟨site.1,⟨site,mem,rfl⟩,rfl⟩
    · rintro ⟨_,⟨site,mem,rfl⟩,rfl⟩
      exact ⟨site,mem,rfl⟩
  constructor
  · rintro ⟨v,_,hi,hj,rfl⟩
    obtain ⟨u,mem,rfl⟩ := (group i v).mp hi
    obtain ⟨v,other,eq⟩ := (group j _).mp hj
    obtain rfl : u = v := (List.cons.inj (List.append_cancel_left eq)).2
    exact ⟨_,mem,other,rfl,(loop_at_use fork atFn redex fire matching mem _).mpr rfl⟩
  · rintro ⟨u,mem,other,rfl,_⟩
    have left := (group i _).mpr ⟨u,mem,rfl⟩
    have right := (group j _).mpr ⟨u,other,rfl⟩
    refine ⟨_,?_,left,right,rfl⟩
    cases i
    · exact List.mem_append_left _ left
    · exact List.mem_append_right _ left

/-- Extend any physical AG prefix so that the native birth report and any
finite collection of other ordinary source cuts factor the same projection.
Each subsequent graph still gives the original four decisions, even if all
descendants of a recorded variable have since been erased. -/
theorem cofinal {id : Nat} (ct : t.Closed) (fork : rootLookup A t id = some d)
    (atFn : d.owner = cut ++ [.fn]) (redex : subtermAt t cut = some (.app (.lam d.body) identityTerm))
    (pre : AG.GraphTrace (LampingReferenceFactor.initial t) g ss) (other : List (CofinalPortResiduals.Cut t)) :
    ∃ (c : CofinalPortResiduals.Cut t) (h : LampingReferenceFactor.GraphFor t) (ds : List AG.Schema),
      c.steps = [cut] ∧ AG.GraphTrace g h ds ∧ ∀ {z ts}, AG.GraphTrace h z ts →
      ∃ (b : Lambda.Labelled.LTerm) (x : Lambda.ParallelHistory (LampingPortContinuation.start t).erase b.erase),
        AG.LabelledGraphProjection (LampingReferenceFactor.initial t) z (.inl ()) ((ss ++ ds) ++ ts) (LampingPortContinuation.start t) b x ∧
        (∀ c' ∈ c :: other, Nonempty (CofinalPortResiduals.Replay c' x)) ∧
        ∀ r : CofinalPortResiduals.Replay c x,
          let w := HistoricalPortReports.read c (LampingPortContinuation.script r.tail) z (ports cut d)
          (∀ i j, BindingChoice.binding w i j ↔ i = j) ∧ BindingChoice.select w = some true := by
  obtain ⟨s,fire,_⟩ := CompiledIdentityWindows.initial_fork_identity fork atFn redex
  let c : CofinalPortResiduals.Cut t := ⟨[cut],s,by simp [FiniteSourceHistory.run,fire]⟩
  obtain ⟨g₀,_,_,_,match₀⟩ := LampingProjection.realize_first ct fire
  have rows := table_at_cut fork atFn redex fire match₀
  have edges : LampingProjection.AccessBinds g₀.net (.inl ()) = CompletePortLamping.lexical s := by
    funext v a
    exact propext (LampingProjection.accessBinds_iff _ _ match₀)
  dsimp only at rows
  rw [edges] at rows
  obtain ⟨h,ds,go,_,cover⟩ := CofinalPortResiduals.common ct pre (c :: other)
  refine ⟨c,h,ds,rfl,go,?_⟩
  intro z ts tail
  obtain ⟨b,x,projection,replays⟩ := cover tail
  refine ⟨b,x,projection,replays,?_⟩
  intro r
  obtain ⟨u,ran,enc⟩ := LampingProjection.replay_history (s := c.term) r.tail.derivation.valid rfl
  have closed : Lambda.Closed (LampingPortContinuation.start t).erase := by
    simpa only [LampingPortContinuation.start,Lambda.Labelled.erase_initLabels] using (LampingProjection.index_scoped t 0).mpr ct
  have matching := (LampingRelativePortReplay.domain closed projection).matching
  dsimp only
  rw [HistoricalPortReports.read_eq ct c ran (enc.symm ▸ matching)]
  exact rows

section Contexts

open AG (Context RootAccess Labelling)
variable {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
variable {g : Graph.Net AG.signature N B W} {root : B}

/-- Two compiler uses end at one physical lambda input. The languages of
terminal contexts accepted along their actual rooted paths are disjoint,
including when the two paths receive different initial contexts. -/
def SeparateEnds (g : Graph.Net AG.signature N B W) (root : B) (l r : Addr) : Prop :=
  ∃ (left right : RootAccess g root) (binder : N) (port : AG.Port (g.label binder).sort),
    HEq port AG.lamBind ∧ AG.accessWord g left.val = l.map LampingProjection.direction ∧
    AG.accessWord g right.val = r.map LampingProjection.direction ∧
    left.val.getLast? = some (g.wire (.inl ⟨binder,port⟩)) ∧ right.val.getLast? = left.val.getLast? ∧
    (∀ a, ∃ b, Labelling g left.val a b) ∧ (∀ a, ∃ b, Labelling g right.val a b) ∧
    ∀ {a b c d}, Labelling g left.val a b → Labelling g right.val c d → b ≠ d

private theorem different_ends (matching : AG.Matches g root (encode t)) (inputs : AG.RootInputs g root)
    (first : binderAt t l = some owner) (second : binderAt t r = some owner) (apart : l ≠ r) :
    SeparateEnds g root l r := by
  obtain ⟨es,left,p,_,_,_,lp,cp,lword,pword,lparts,_,pfinish,_⟩ := (LampingBindingCursor.binding_iff matching).mp first
  obtain ⟨fs,right,q,_,_,_,rq,cq,rword,qword,rparts,_,qfinish,_⟩ := (LampingBindingCursor.binding_iff matching).mp second
  have parent : p = q := matching.accessWord_injective (pword.trans qword.symm)
  have equate := pfinish.symm.trans ((congrArg (fun x : RootAccess g root => x.val.getLast?) parent).trans qfinish)
  have ends := congrArg g.wire.mate (Option.some.inj equate)
  simp only [Graph.Pairing.involutive] at ends
  have same := Sum.inl.inj ends
  have node := congrArg Sigma.fst same
  have sameBind : (⟨lp.binder,lp.bind⟩ : (n : N) × AG.Port (g.label n).sort) = ⟨rq.binder,rq.bind⟩ :=
    Sigma.ext node (lp.bind_role.trans rq.bind_role.symm)
  have finishL : left.val.getLast? = some (g.wire (.inl ⟨lp.binder,lp.bind⟩)) := by
    simp [lparts,List.getLast?_append,lp.finish]
  have finishR : right.val.getLast? = left.val.getLast? := by
    simp [rparts,List.getLast?_append,rq.finish,finishL,sameBind]
  refine ⟨left,right,lp.binder,lp.bind,lp.bind_role,lword,rword,finishL,finishR,inputs.access left,inputs.access right,?_⟩
  intro a b c d labL labR eq
  subst d
  have paths := (labL.rooted_terminal_unique g left.property.1.2 left.property.2.1
    labR right.property.1.2 right.property.2.1 finishR.symm).1
  have addresses := lword.symm.trans ((congrArg (AG.accessWord g) paths).trans rword)
  have inverse (xs : Addr) : LampingProjection.address (xs.map LampingProjection.direction) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> exact congrArg (_ :: ·) ih
  exact apart ((inverse l).symm.trans ((congrArg LampingProjection.address addresses).trans (inverse r)))

/-- For each compiler branch use the actual upstream address, endpoint and
context test, uniformly on every graph matching the same input term. -/
theorem source_contexts (matching : AG.Matches g root (encode t)) (inputs : AG.RootInputs g root)
    (truth : SourceForkRequests.Truth t q) (left : l ∈ q.left) (right : r ∈ q.right) :
    SeparateEnds g root l r :=
  different_ends matching inputs (truth.lexical _ (List.mem_append_left _ left))
    (truth.lexical _ (List.mem_append_right _ right)) (fun eq => truth.separate _ left (eq ▸ right))

end Contexts

/-- Recover both complete producer ancestries of an arbitrary native
fan contact. Every original fork on either side has disjoint upstream
context outputs at one real lambda binding port of the complete initial
graph. The native trace and principal wire are the only run premises. -/
theorem meeting_origins (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) :
    ∃ x y, BilateralPortAncestry.origin (SourceForkRequests.lookup A t) r.past p = some x ∧
      BilateralPortAncestry.origin (SourceForkRequests.lookup A t) r.past n = some y ∧
      ∀ q ∈ x.leaves ++ y.leaves, (∃ id, SourceForkRequests.lookup A t id = some q) ∧
        ∀ l ∈ q.left, ∀ v ∈ q.right, SeparateEnds (AG.ActualNet.initial (encode t)).net (.inl ()) l v := by
  obtain ⟨x,hx,_,lx⟩ := BilateralPortAncestry.live ct pre live.2.1 (.inl rfl)
  obtain ⟨y,hy,_,ly⟩ := BilateralPortAncestry.live ct pre live.2.2.1 (.inr rfl)
  have closed := (LampingProjection.index_scoped t 0).mpr ct
  have matching := AG.encode_closed_matches (encode t) closed 0
  have inputs := (AG.encode_closed_independence (encode t) closed 0).rootInputs
  refine ⟨x,y,hx,hy,?_⟩
  intro q mem
  obtain ⟨id,truth⟩ := (List.mem_append.mp mem).elim (lx q) (ly q)
  exact ⟨id,fun _ left _ right => source_contexts matching inputs truth left right⟩

/-- In any native meeting, each ancestral pair of compiler leaves yields
a particular AG fan node, calculated level and O/star route in the source
translation, together with two disjoint binder-context observations. -/
theorem addressed_meeting (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) :
    ∃ x y, BilateralPortAncestry.origin (SourceForkRequests.lookup A t) r.past p = some x ∧
      BilateralPortAncestry.origin (SourceForkRequests.lookup A t) r.past n = some y ∧
      ∀ q ∈ x.leaves ++ y.leaves, ∃ id d, SourceForkRequests.lookup A t id = some q ∧
        rootLookup A t id = some d ∧ q.owner = d.owner ∧
        ∀ l ∈ q.left, ∀ v ∈ q.right, SeparateEnds (AG.ActualNet.initial (encode t)).net (.inl ()) l v ∧
          ∃ u ∈ arm d false, ∃ w ∈ arm d true, l = d.owner ++ .body :: u ∧ v = d.owner ++ .body :: w ∧
            NativeFanOriginAddress.Addressed t d u w := by
  obtain ⟨x,y,hx,hy,origins⟩ := meeting_origins ct pre live
  refine ⟨x,y,hx,hy,?_⟩
  intro q leaf
  obtain ⟨⟨id,found⟩,contexts⟩ := origins q leaf
  obtain ⟨d,hit,_,owner,left,right,_⟩ := SourceForkRequests.lookup_spec found
  refine ⟨id,d,found,hit,owner,?_⟩
  intro l hl v hv
  refine ⟨contexts l hl v hv,?_⟩
  rw [left] at hl
  rw [right] at hv
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  have a : s.1 ∈ arm d false := List.mem_map_of_mem (f := Prod.fst) hs
  have b : z.1 ∈ arm d true := List.mem_map_of_mem (f := Prod.fst) hz
  exact ⟨_,a,_,b,rfl,rfl,NativeFanOriginAddress.compiled_routes hit a b⟩

end S8S10.PortOrigin.NativeFanSemanticCorrespondence

