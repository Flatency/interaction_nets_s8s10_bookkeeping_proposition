import S8S10.NativePortInduction
import S8S10.CompilerForkPortBindings
import S8S10.DemandSkeletonTransport

namespace S8S10.PortOrigin.DemandProducerPortBindings

open AffineAdminPatch (shapePreserving unary syntaxTag)
open CompiledSiteNames (Name)
open TotalProducerHistory (Tree rhs)
open CompleteMeetingKeys (vertex)
open DemandSkeletonCuts (names ordinal residual parent)
open DemandSkeletonRead (socket)
open DemandWirePaths (Path)

abbrev Producer := Tree Name

private def leftParent (a : Tag) (net : Net Tag) (slot : Nat) : Bool :=
  !unary a && ordinal net slot == 0

/-- A visible output of a demand patch has one visible parent. The ordinal
    counts declared non-unary outputs, so rotation can retain both applications. -/
def demandParent (a : Action) (slot : Nat) : Option Bool := do
  guard (shapePreserving a.positive a.negative)
  let net ← rhs a
  let tag ← net.nodes.lookup slot
  guard (!unary tag)
  return leftParent a.positive net slot

/-- Follow only visible residuals of native demand rules. A copying, beta
    or other producer is returned with its full history and both parents. -/
def basis : Producer → Producer
  | .input n => .input n
  | .output a slot p n =>
    match demandParent a slot with
    | some true => basis p
    | some false => basis n
    | none => .output a slot p n

private def checked (a b : Tag) (net : Net Tag) := net.nodes.all fun (k,t) =>
  let old := if leftParent a net k then a else b
  unary t || (!unary old && syntaxTag old == syntaxTag t)

private theorem rule_table (shape : shapePreserving a b = true)
    (patch : nativeRhs bit a b = some net) : checked a b net = true := by
  cases a <;> cases b <;> first | contradiction | skip
  all_goals cases bit <;> cases patch <;> decide +kernel

private theorem parent_tag (shape : shapePreserving a.positive a.negative = true)
    (rule : rhs a = some net) (decl : net.nodes.lookup slot = some tag) (ordinary : unary tag = false) :
    let old := if leftParent a.positive net slot then a.positive else a.negative
    unary old = false ∧ syntaxTag old = syntaxTag tag := by
  obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp decl
  have mem : (slot,tag) ∈ net.nodes := by simp [eq]
  have ok := List.all_eq_true.mp (rule_table shape rule) (slot,tag) mem
  simpa only [ordinary,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] using ok

private theorem names_append (xs ys : List Frame) (id : Nat) :
    names (xs ++ ys) id = names ys (names xs id) := by
  induction xs generalizing id with
  | nil => rfl
  | cons f xs ih =>
    simp only [List.cons_append,names,residual]
    split <;> exact ih _

/-- Rewind any shape-preserving suffix from its endpoint. The physical name
    is reset at the given cut, which may follow arbitrary earlier native
    choices. The recovered producer and source-side port layout use that ID. -/
theorem rewind (path : Schedule.Trace (RefFire o) fs r u)
    (shape : ∀ f ∈ fs, shapePreserving f.action.positive f.action.negative = true)
    {id : Nat} (hit : vertex t u id tag = some tree) (ordinary : unary tag = false) :
    ∃ oldTag oldTree, vertex t r (names fs.reverse id) oldTag = some oldTree ∧
      unary oldTag = false ∧ syntaxTag oldTag = syntaxTag tag ∧ basis tree = basis oldTree := by
  induction path generalizing id tag tree with
  | nil => exact ⟨_,_,hit,ordinary,rfl,rfl⟩
  | @cons r f mid fs u fire tail ih =>
    obtain ⟨midTag,midTree,named,om,kind,stable⟩ :=
      ih (fun g mem => shape g (List.mem_cons_of_mem _ mem)) hit ordinary
    let k := names fs.reverse id
    have after_ : mid.past = f :: r.past := by cases fire; rfl
    have larger : TotalProducerHistory.extract
        (CompiledSiteNames.seed (SourcePlacementRecovery.placement r) t) r.initialNet (f :: r.past)
        k midTag = some midTree := by
      simpa only [vertex,SourcePlacementRecovery.placement,fire.initialNet_eq,after_,k] using named
    change ∃ a p, vertex t r (names (f :: fs).reverse id) a = some p ∧ _
    rw [List.reverse_cons,names_append]
    change ∃ a p, vertex t r (names [f] k) a = some p ∧ _
    have stepShape := shape f (List.mem_cons_self ..)
    by_cases old : k < f.before.nextId
    · exact ⟨_,_,by simpa only [names,residual,if_pos old] using
          (TotalProducerHistory.old_input old larger).2,om,kind,stable⟩
    · obtain ⟨net,p,n,patch,decl,left,right,rfl⟩ := TotalProducerHistory.born old larger
      let slot := k - f.before.nextId
      have accept : demandParent f.action slot = some (leftParent f.action.positive net slot) := by
        simp [demandParent,stepShape,patch,slot,decl,om,guard]
      have parentOK := parent_tag stepShape patch decl om
      have selected : names [f] k = if leftParent f.action.positive net slot then f.positiveId else f.negativeId := by
        change residual _ _ _ _ ((rhs f.action).getD default) _ _ = _
        simp only [residual,if_neg old,patch,Option.getD_some,names,parent,leftParent,slot]
        rfl
      dsimp only [slot] at accept selected
      rw [selected]
      cases side : leftParent f.action.positive net (k - f.before.nextId) <;>
        simp only [side,Bool.false_eq_true,↓reduceIte] at parentOK ⊢
      · exact ⟨_,_,right,parentOK.1,parentOK.2.trans kind,
          stable.trans (by simp only [basis,accept,side])⟩
      · exact ⟨_,_,left,parentOK.1,parentOK.2.trans kind,
          stable.trans (by simp only [basis,accept,side])⟩

/-- At the compiler cut the basis identifies the actual input cell. In
    particular the input and the present application may use opposite
    APP/LAPP physical layouts for the same logical socket. -/
theorem input {id : Nat} (path : Schedule.Trace (RefFire o) fs (refInit A t) u)
    (shape : ∀ f ∈ fs, shapePreserving f.action.positive f.action.negative = true)
    (named : vertex t u id tag = some tree) (ordinary : unary tag = false) :
    ∃ oldTag name, (names u.past id,oldTag) ∈ (compileRoot A t).nodes ∧
      vertex t (refInit A t) (names u.past id) oldTag = some (.input name) ∧
      unary oldTag = false ∧ syntaxTag oldTag = syntaxTag tag ∧ basis tree = .input name := by
  have log : u.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace path
  obtain ⟨oldTag,tree',atSeed,keep,kind,eq⟩ := rewind path shape named ordinary
  obtain ⟨name,rfl,mem,_⟩ := TotalProducerHistory.base_input atSeed
  exact ⟨oldTag,name,log ▸ mem,log ▸ atSeed,keep,kind,eq⟩

/-- Each original compiler fork recovered from a demand suffix still has
    both of its ordered branches. At the input cut they select exactly the
    indicated source variables and their binder in every matching AG. -/
theorem fork_bindings {id : Nat} {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B]
    [Lamping.Graph.FiniteNames W] {g : Lamping.Graph.Net Lamping.AG.signature N B W} {root : B}
    (ct : t.Closed) (path : Schedule.Trace (RefFire o) fs (refInit A t) u)
    (shape : ∀ f ∈ fs, shapePreserving f.action.positive f.action.negative = true)
    (mem : (id,Tag.dupNeg) ∈ u.net.nodes) (matchesTerm : Lamping.AG.Matches g root (LampingProjection.encode t)) :
    ∃ tree name q, vertex t u id .dupNeg = some tree ∧ basis tree = .input name ∧
      SourceForkRequests.lookup A t (names u.past id) = some q ∧
      (∀ v ∈ q.left, v ∉ q.right) ∧ ∀ i : Bool, ∃ arm,
        ProducerForkPorts.map t (compileRoot A t) false (basis tree) [] (FiniteSourceHistory.initial t) i = some arm ∧
        ∀ v a, arm v a = true ∧ (∃ es, LampingBindingCursor.LexicalLoop g root v a es) ↔
          v ∈ (if i then q.right else q.left) ∧ a = q.owner := by
  obtain ⟨tree,named⟩ := (CompleteMeetingKeys.resident ct path.steps).mp mem
  obtain ⟨oldTag,name,live,atSeed,_,kind,frozen⟩ := input path shape named rfl
  have tag : oldTag = .dupNeg := by cases oldTag <;> first | rfl | contradiction
  subst oldTag
  obtain ⟨src,q,seen,req,sep,branches⟩ := CompilerForkPortBindings.graph_bindings ct live matchesTerm
  cases Option.some.inj (seen.symm.trans atSeed)
  exact ⟨tree,name,q,named,frozen,req,sep,frozen ▸ branches⟩

open DemandSkeletonInventory (Named)
open DemandSkeletonPaths (socketOf OrdinaryEnd NamesInjective)
open DemandSkeletonCuts (Admits)

private theorem relative_cuts (path : Schedule.Trace (RefFire o) fs r u)
    (wf : r.net.WellFormed nativeSignature bd)
    (shape : ∀ f ∈ fs, shapePreserving f.action.positive f.action.negative = true)
    (label : Nat → Nat) (unique : Named r.net label) :
    let after := fun i => label (names fs.reverse i)
    Named u.net after ∧ ∀ vis, Admits r.net label vis ↔ Admits u.net after vis := by
  induction path generalizing label with
  | nil => exact ⟨unique,fun _ => Iff.rfl⟩
  | @cons r f mid fs u fire tail ih =>
    have head := shape f (List.mem_cons_self ..)
    have later := fun f mem => shape f (List.mem_cons_of_mem _ mem)
    have wf' := fire.wellFormed wf
    cases fire with
    | @fire i j a b patch active chosen =>
      let next := residual r.net.nextId i j a patch label
      have inventory := DemandSkeletonInventory.step wf active head chosen label unique
      obtain ⟨named,cuts⟩ := ih wf' later next inventory.right
      have once (v : Nat) : label (names [frameOf o r i j a b] v) = next v := by
        change label (residual _ _ _ _ ((rhs (actionOf a b (o r i j))).getD default) _ v) = next v
        have selected : rhs (actionOf a b (o r i j)) = some patch := (Lineage.actual_patch ..).trans chosen
        rw [selected]
        simp only [frameOf,actionOf,Option.getD_some]
        unfold next residual
        split <;> rfl
      have composed : (fun k => label (names (frameOf o r i j a b :: fs).reverse k)) =
          fun k => next (names fs.reverse k) := by
        funext k
        rw [List.reverse_cons,names_append,once]
      dsimp only
      rw [composed]
      exact ⟨named,fun vis => (DemandSkeletonCuts.step wf active head chosen label vis).trans (cuts vis)⟩

private theorem observed_path (wf : g.WellFormed nativeSignature bd) (named : Named g label)
    (ox : OrdinaryEnd g x) (oy : OrdinaryEnd g y) :
    Path g x y ↔ socketOf g label x ≠ socketOf g label y ∧
      ∀ vis, Admits g label vis → vis (socketOf g label x) = vis (socketOf g label y) := by
  have unique : NamesInjective g label := by
    intro i j a b lx ly vx vy
    exact named ⟨a,lx,vx,rfl⟩ ⟨b,ly,vy,rfl⟩
  constructor
  · intro p
    have ne := p.distinct (.of_wellFormed wf)
    exact ⟨fun eq => ne (DemandSkeletonPaths.socketOf_injective unique ox oy eq),
      (DemandSkeletonPaths.path_iff_admits wf unique ox oy ne).mp p⟩
  · rintro ⟨ne,cuts⟩
    exact (DemandSkeletonPaths.path_iff_admits wf unique ox oy
      (fun eq => ne (congrArg (socketOf g label) eq))).mpr cuts

/-- A present visible cell and its unique physical predecessor ID at a
    chosen cut, together with the full producer there and its logical tag. -/
structure AtCut (t : Term) (r u : RefState) (before after : Nat) (tag : Tag) where
  oldTag : Tag
  earlier : Producer
  current : Producer
  oldVertex : vertex t r before oldTag = some earlier
  newVertex : vertex t u after tag = some current
  ordinary : unary oldTag = false
  kind : syntaxTag oldTag = syntaxTag tag
  inherited : basis current = basis earlier

/-- Resolve two producers across a demand suffix and compare every pair of
    their ordered physical sockets through unary wires. The starting cut can
    follow beta, erasure, or COMM. Rotation uses the physical APP/LAPP slots
    for the same logical port on each side of the equivalence. -/
theorem port_paths (ct : t.Closed) (pre : Schedule.Trace (RefFire o) past (refInit A t) r)
    (path : Schedule.Trace (RefFire o) fs r u)
    (shape : ∀ f ∈ fs, shapePreserving f.action.positive f.action.negative = true)
    (left : (i,a) ∈ u.net.nodes) (right : (j,b) ∈ u.net.nodes)
    (va : unary a = false) (vb : unary b = false) :
    ∃ x : AtCut t r u (names fs.reverse i) i a, ∃ y : AtCut t r u (names fs.reverse j) j b,
      ∀ k l, Path r.net (socket x.oldTag (names fs.reverse i) k) (socket y.oldTag (names fs.reverse j) l) ↔
        Path u.net (socket a i k) (socket b j l) := by
  have after_ := (pre.append path).steps
  have recover {n : Nat} {s : Tag} (live : (n,s) ∈ u.net.nodes) (vis : unary s = false) :
      Nonempty (AtCut t r u (names fs.reverse n) n s) := by
    obtain ⟨tree,h⟩ := (CompleteMeetingKeys.resident ct after_).mp live
    obtain ⟨old,p,src,ordinary,kind,stable⟩ := rewind path shape h vis
    exact ⟨⟨old,p,tree,src,h,ordinary,kind,stable⟩⟩
  obtain ⟨x⟩ := recover left va
  obtain ⟨y⟩ := recover right vb
  have ox := (CompleteMeetingKeys.resident ct pre.steps).mpr ⟨x.earlier,x.oldVertex⟩
  have oy := (CompleteMeetingKeys.resident ct pre.steps).mpr ⟨y.earlier,y.oldVertex⟩
  have wf := reference_compiled_wellFormed ct pre.steps
  have wf' := reference_compiled_wellFormed ct after_
  have start : Named r.net id := DemandSkeletonInventory.named_initial r.net
  obtain ⟨stop,cuts⟩ := relative_cuts path wf shape id start
  refine ⟨x,y,fun k l => ?_⟩
  unfold socket
  rw [observed_path wf start (.port ox x.ordinary _) (.port oy y.ordinary _),
    observed_path wf' stop (.port left va _) (.port right vb _)]
  simp only [socketOf,DemandSkeletonCuts.tag_live wf ox,DemandSkeletonCuts.tag_live wf oy,
    DemandSkeletonCuts.tag_live wf' left,DemandSkeletonCuts.tag_live wf' right,
    DemandSkeletonRead.syntaxSlot_involutive,id_eq]
  exact and_congr_right fun _ => forall_congr' fun vis => imp_congr_left (cuts vis)

private def inside (cells : List Nat) : Endpoint → Bool
  | .pin _ => true
  | .port n _ => cells.contains n

/-- A finite physical support, including its wires to boundary pins. -/
def fragment (g : Net Tag) (cells : List Nat) : Net Tag :=
  ⟨g.nodes.filter (fun e => cells.contains e.1),
   g.wires.filter (fun e => inside cells e.1 && inside cells e.2)⟩

private theorem kept_node {n : Nat} (delay : Schedule.Trace (RefFire o) fs r u) (live : (n,a) ∈ r.net.nodes)
    (away : ∀ f ∈ fs, n ≠ f.positiveId ∧ n ≠ f.negativeId) :
    (n,a) ∈ u.net.nodes ∧ vertex t u n a = vertex t r n a := by
  induction delay with
  | nil => exact ⟨live,rfl⟩
  | @cons r f mid fs u fire tail ih =>
    have disjoint := away f (.head _)
    have next : (n,a) ∈ mid.net.nodes := by cases fire; exact contract_retains_node live disjoint.1 disjoint.2
    have old : n < f.before.nextId := by cases fire; exact r.net.lt_nextId_of_mem live
    obtain ⟨mem,eq⟩ := ih next (fun e h => away e (.tail _ h))
    exact ⟨mem,eq.trans (NativePortInduction.survivor fire old disjoint.1 disjoint.2)⟩

private theorem kept_wire (delay : Schedule.Trace (RefFire o) fs r u) (w : r.net.HasWire x y)
    (away : ∀ f ∈ fs, x.away f.positiveId f.negativeId ∧ y.away f.positiveId f.negativeId) :
    u.net.HasWire x y := by
  induction delay with
  | nil => exact w
  | @cons r f mid fs u fire tail ih =>
    have disjoint := away f (.head _)
    apply ih _ (fun e h => away e (.tail _ h))
    cases fire
    exact w.elim (fun m => .inl (contract_retains_wire m disjoint.1 disjoint.2))
      (fun m => .inr (contract_retains_wire m disjoint.2 disjoint.1))

/-- A delay may contain arbitrary copying, erasing, and fan meetings outside
    a specified finite support. All its resident producer keys and every
    path certified inside that support survive at the same physical ports. -/
theorem untouched (delay : Schedule.Trace (RefFire o) fs r u) (cells : List Nat)
    (away : ∀ n ∈ cells, ∀ f ∈ fs, n ≠ f.positiveId ∧ n ≠ f.negativeId) :
    (∀ n ∈ cells, ∀ tag, (n,tag) ∈ r.net.nodes → vertex t u n tag = vertex t r n tag) ∧
      ∀ {x y}, Path (fragment r.net cells) x y → Path u.net x y := by
  have keep {n tag} (live : (n,tag) ∈ (fragment r.net cells).nodes) : (n,tag) ∈ u.net.nodes := by
    obtain ⟨mem,inside⟩ := List.mem_filter.mp live
    exact (kept_node (t := t) delay mem (away n (List.contains_iff_mem.mp inside))).1
  have external {e : Endpoint} (h : inside cells e = true) {f} (mem : f ∈ fs) :
      e.away f.positiveId f.negativeId := by
    cases e with
    | pin => trivial
    | port n k => exact away n (List.contains_iff_mem.mp h) f mem
  have wire {x y} (link : (fragment r.net cells).HasWire x y) : u.net.HasWire x y := by
    rcases link with w | w
    · obtain ⟨m,b⟩ := List.mem_filter.mp w
      obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp b
      exact kept_wire delay (.inl m) (fun _ mem => ⟨external hx mem,external hy mem⟩)
    · obtain ⟨m,b⟩ := List.mem_filter.mp w
      obtain ⟨hy,hx⟩ := Bool.and_eq_true_iff.mp b
      exact kept_wire delay (.inr m) (fun _ mem => ⟨external hx mem,external hy mem⟩)
  refine ⟨fun n mem tag live => (kept_node delay live (away n mem)).2,?_⟩
  intro x y p
  induction p with
  | wire w => exact .wire (wire w)
  | hop w a _ ih =>
    apply Path.hop (wire w) _ ih
    cases a with
    | out live unary => exact .out (keep live) unary
    | back live unary => exact .back (keep live) unary

private abbrev throughLam := actionOf .lam .nfrcNeg false
private abbrev throughFan := actionOf .nfrcPos .dupNeg false

/-- A genuine negative demand meeting a lambda retains the lambda producer
    and sends the two waves down the binder and body wires respectively. -/
theorem at_binder (fire : RefFire o r f u) (pos : f.action.positive = .lam)
    (neg : f.action.negative = .nfrcNeg) (left : vertex t r f.positiveId .lam = some p)
    (right : vertex t r f.negativeId .nfrcNeg = some n) :
    vertex t u f.before.nextId .lam = some (.output f.action 0 p n) ∧
    basis (.output f.action 0 p n) = basis p ∧ ∀ body : Bool,
      vertex t u (f.before.nextId + (1 + body.toNat)) (if body then .nfrcNeg else .nfrcPos) =
        some (.output f.action (1 + body.toNat) p n) ∧
      u.net.HasWire (.port f.before.nextId (1 + body.toNat))
        (.port (f.before.nextId + (1 + body.toNat)) 1) := by
  cases fire with
  | @fire i j a b patch active chosen =>
    change a = .lam at pos
    change b = .nfrcNeg at neg
    subst a; subst b
    change some _ = some patch at chosen
    cases chosen
    let edge := RefFire.fire (oracle := o) active (by rfl : nativeRhs (o r i j) .lam .nfrcNeg = _)
    refine ⟨NativePortInduction.newborn edge left right rfl (slot := 0) rfl,?_,?_⟩
    · change basis (.output throughLam 0 p n) = basis p
      rfl
    · intro body
      constructor
      · cases body <;> exact NativePortInduction.newborn edge left right rfl rfl
      · change (contract ..).HasWire (.port (r.net.nextId + 0) _) (.port _ _)
        apply contract_internal_wire
        cases body <;> decide

/-- A lexical or previously copied negative fan crosses a positive demand.
    Its third output retains the fan producer. Each physical arm reaches
    its own copy of the demand, with the original branch order. -/
theorem crossing (fire : RefFire o r f u) (pos : f.action.positive = .nfrcPos)
    (neg : f.action.negative = .dupNeg) (left : vertex t r f.positiveId .nfrcPos = some p)
    (right : vertex t r f.negativeId .dupNeg = some n) :
    vertex t u (f.before.nextId + 2) .dupNeg = some (.output f.action 2 p n) ∧
    basis (.output f.action 2 p n) = basis n ∧ ∀ branch : Bool,
      vertex t u (f.before.nextId + branch.toNat) .nfrcPos = some (.output f.action branch.toNat p n) ∧
      u.net.HasWire (.port (f.before.nextId + 2) (1 + branch.toNat))
        (.port (f.before.nextId + branch.toNat) 1) := by
  cases fire with
  | @fire i j a b patch active chosen =>
    change a = .nfrcPos at pos
    change b = .dupNeg at neg
    subst a; subst b
    change some _ = some patch at chosen
    cases chosen
    let edge := RefFire.fire (oracle := o) active (by rfl : nativeRhs (o r i j) .nfrcPos .dupNeg = _)
    refine ⟨NativePortInduction.newborn edge left right rfl (slot := 2) rfl,?_,?_⟩
    · change basis (.output throughFan 2 p n) = basis n
      rfl
    · intro branch
      constructor
      · cases branch <;> exact NativePortInduction.newborn edge left right rfl rfl
      · apply contract_internal_wire
        cases branch <;> decide

namespace AllLAPP

def start := refInit allLAPP ReferenceExamples.dupTerm
def moves : List Trace.Move := [⟨1,0,.lam,.nfrcNeg⟩,⟨5,3,.nfrcPos,.dupNeg⟩]
def state := Trace.runScript start moves
def tree : Producer := .output throughFan 2
  (.output throughLam 1 (.input (.site [] .syntax)) (.input .root)) (.input (.site [] (.fork [])))
def request : SourceForkRequests.Request := ⟨[],[.body,.arg],[[.body,.fn]],[[.body,.arg]]⟩

end AllLAPP

/-- In λx.x x the root demand crosses the binder's real lexical fork. The
    full tree records the unreadable demand. Its basis recovers both source
    uses, and the current fan arms go through different demand copies to
    the function and argument sockets of the frozen body application. -/
theorem allLAPP_inherited (o : Oracle) :
    Schedule.Steps (RefStep o) 2 AllLAPP.start AllLAPP.state ∧
    vertex ReferenceExamples.dupTerm AllLAPP.state 9 .dupNeg = some AllLAPP.tree ∧
    SocketCausality.atNode AllLAPP.state 9 .dupNeg = none ∧
    basis AllLAPP.tree = .input (.site [] (.fork [])) ∧
    ProducerForkPorts.request ReferenceExamples.dupTerm AllLAPP.start.net (basis AllLAPP.tree) = some AllLAPP.request ∧
    AllLAPP.state.net.HasWire (.port 9 0) (.port 4 1) ∧
    ∀ arm : Bool, Path AllLAPP.state.net (.port 9 (1 + arm.toNat)) (socket .lapp 2 (if arm then 1 else 0)) := by
  refine ⟨Trace.script_reachable o AllLAPP.start AllLAPP.moves (by decide +kernel),
    by decide +kernel,by decide +kernel,rfl,by decide +kernel,by unfold Net.HasWire; decide +kernel,?_⟩
  intro arm
  cases arm
  · exact .hop (p := .port 7 1) (q := .port 7 0) (by unfold Net.HasWire; decide +kernel)
      (.back (t := .nfrcPos) (by decide +kernel) (.inr (.inr rfl))) (.wire (by unfold Net.HasWire; decide +kernel))
  · exact .hop (p := .port 8 1) (q := .port 8 0) (by unfold Net.HasWire; decide +kernel)
      (.back (t := .nfrcPos) (by decide +kernel) (.inr (.inr rfl))) (.wire (by unfold Net.HasWire; decide +kernel))

/-- Before a demand suffix exposes a fan meeting, its two predecessors
    already have a complete key at the chosen cut and a principal path
    through unary demand. Each of the four ordered auxiliary path tests
    agrees across the suffix. This also applies after earlier fan choices. -/
theorem waiting (ct : t.Closed) (pre : Schedule.Trace (RefFire o) past (refInit A t) r)
    (delay : Schedule.Trace (RefFire o) fs r u)
    (shape : ∀ f ∈ fs, shapePreserving f.action.positive f.action.negative = true)
    (live : HistoryOracle.LiveFan u p n) :
    let i := names fs.reverse p
    let j := names fs.reverse n
    ∃ old now, CompleteMeetingKeys.key t r i j = some old ∧ CompleteMeetingKeys.key t u p n = some now ∧
      basis now.1 = basis old.1 ∧ basis now.2 = basis old.2 ∧ Path r.net (.port i 0) (.port j 0) ∧
      ∀ x y : Bool, Path r.net (.port i (1 + x.toNat)) (.port j (1 + y.toNat)) ↔
        Path u.net (.port p (1 + x.toNat)) (.port n (1 + y.toNat)) := by
  obtain ⟨pos,neg,paths⟩ := port_paths ct pre delay shape live.2.1 live.2.2.1 rfl rfl
  have ptag : pos.oldTag = .dupPos := by
    have kind := pos.kind
    cases eq : pos.oldTag <;> rw [eq] at kind <;> first | rfl | contradiction
  have ntag : neg.oldTag = .dupNeg := by
    have kind := neg.kind
    cases eq : neg.oldTag <;> rw [eq] at kind <;> first | rfl | contradiction
  rw [ptag,ntag] at paths
  exact ⟨(pos.earlier,neg.earlier),(pos.current,neg.current),
    CompleteMeetingKeys.key_iff.mpr ⟨by simpa only [ptag] using pos.oldVertex,
      by simpa only [ntag] using neg.oldVertex⟩,
    CompleteMeetingKeys.key_iff.mpr ⟨pos.newVertex,neg.newVertex⟩,pos.inherited,neg.inherited,
    (paths 0 0).mpr (.wire live.2.2.2.2.2),fun x y => paths (1 + x.toNat) (1 + y.toNat)⟩

end S8S10.PortOrigin.DemandProducerPortBindings
