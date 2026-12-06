import S8S10.IdentityForkPhysicalPorts
import S8S10.CopiedSubtreeWiresCore
import S8S10.CompilerForkPredecessor

namespace S8S10.PortOrigin.SocketCausality

open Source (Addr)
open PropagatedSocket (Socket)
open GroupedRequestMachine (Record absoluteUses)
open GroupedRequestOrigins (route)

/-- Original syntax occurrences and binder-tree splits are named by
    addresses in the source term. The divider is the first right use. -/
inductive Object where
  | application (address : Addr)
  | lambda (address : Addr)
  | fork (owner divider : Addr)
  deriving Repr, DecidableEq

/-- Original syntax and fork splits have lexical names. Each subsequent
    vertex names an actual earlier interaction and its native output slot.
    The two parent positions are ordered by polarity. -/
inductive Tree where
  | input (source : Object)
  | output (action : Action) (slot : Nat) (positive negative : Tree)
  deriving Repr, DecidableEq

private def source (g : Net Tag) := Readback.graphInput? (graphOf g)
private def fork (g : Net Tag) (id : Nat) :=
  (source g).bind fun t => Compiler.CompiledForks.rootLookup (SourcePlacementRecovery.fromGraph g) t id

private def leaf (g : Net Tag) (id : Nat) (tag : Tag) : Option Object := do
  let t ← source g
  let loc := syntaxLocations g [] (.port 0 0) t
  match tag with
  | .lam => (loc.lookup (.lambda id)).map Object.lambda
  | .app | .lapp => (loc.lookup (.application id)).map Object.application
  | .dupNeg => do
    let d ← fork g id
    return .fork d.owner (← (absoluteUses d true).head?)
  | _ => none

def resolve (g : Net Tag) (name : Object) :=
  g.nodes.find? fun (id,tag) => leaf g id tag == some name

private def rhs (a : Action) := nativeRhs (a.pairing.getD false) a.positive a.negative

/-- A round trip at the compiled leaves makes a successful name sufficient
    to recover its actual seed on this input. No allocated handle occurs
    in the resulting tree. -/
def extract (g : Net Tag) : List Frame → Nat → Tag → Option Tree
  | [],id,tag => do
    let name ← leaf g id tag
    guard (resolve g name == some (id,tag))
    return .input name
  | f :: fs,id,tag =>
    if id < f.before.nextId then do
      guard (id != f.positiveId && id != f.negativeId)
      extract g fs id tag
    else do
      let slot := id - f.before.nextId
      let patch ← rhs f.action
      guard (patch.nodes.lookup slot == some tag)
      return .output f.action slot (← extract g fs f.positiveId f.action.positive)
        (← extract g fs f.negativeId f.action.negative)

def atNode (r : RefState) := extract r.initialNet r.past

variable {id : Nat}

/-- Interpret the same causal tree under any physical seed. In particular
    the source-side recognition test never reads this interpretation. -/
def physical (g : Net Tag) (seed : FrontCopyReplay.Labels) : Tree → Record
  | .input name => (resolve g name).bind fun (id,tag) => seed id tag
  | .output a slot pos neg => (rhs a).bind fun patch =>
    FrontCopyMachine.newborn a.positive a.negative (physical g seed pos) (physical g seed neg) patch slot

private def group (g : Net Tag) (sourceName : Object) (b : Bool) : Option (List Addr) := do
  let .fork _ _ := sourceName | none
  let (id,_) ← resolve g sourceName
  return absoluteUses (← fork g id) b

def groups (g : Net Tag) : Tree → Bool → Option (List Addr)
  | .input obj,b => group g obj b
  | .output a slot pos neg,b => do
    let (left,_,bs) ← PropagatedSocket.frontLayout a slot
    if left then groups g pos (bs.get b) else groups g neg (bs.get b)

private def locations (g : Net Tag) (t : Term) (key : Location) :=
  (syntaxLocations g [] (.port 0 0) t).lookup key

private def locatedFocus (g : Net Tag) (obj : Object) (tag : Tag) (aux : Nat) := do
  let t ← source g
  let (id,originalTag) ← resolve g obj
  guard (tag == originalTag)
  PropagatedSocket.focus (locations g t) (fork g) [] id tag aux

/-- Interpret the source occurrence supplied by the object socket and the
    copy coordinate supplied by the moving fan separately. -/
def socket (g : Net Tag) (tree : Tree) (b : Bool) : Option Socket := do
  let .output a slot pos neg := tree | none
  let (left,aux,_) ← PropagatedSocket.frontLayout a slot
  let .input obj := if left then neg else pos | none
  let focus ← locatedFocus g obj (if left then a.negative else a.positive) aux
  return ⟨focus,← groups g tree b⟩

def table (g : Net Tag) (before after_ : Development.Marked) (pos neg : Tree) (i j : Bool) := do
  let p ← socket g pos i
  let n ← socket g neg j
  return (PropagatedSocket.wires before after_ p).filter (PropagatedSocket.wires before after_ n).contains

theorem base_input (hit : extract g [] id tag = some tree) :
    ∃ name, tree = .input name ∧ leaf g id tag = some name ∧ resolve g name = some (id,tag) := by
  obtain ⟨name,found,rest⟩ := Option.bind_eq_some_iff.mp hit
  simp only [guard] at rest
  split at rest <;> try contradiction
  cases rest
  exact ⟨name,rfl,found,beq_iff_eq.mp (by assumption)⟩

theorem old_input (old : id < f.before.nextId) (hit : extract g (f::fs) id tag = some tree) :
    (id ≠ f.positiveId ∧ id ≠ f.negativeId) ∧ extract g fs id tag = some tree := by
  simp only [extract,if_pos old,guard] at hit
  split at hit <;> try contradiction
  exact ⟨by simpa using (by assumption : (id != f.positiveId && id != f.negativeId) = true),hit⟩

theorem born (fresh : ¬id < f.before.nextId) (hit : extract g (f::fs) id tag = some tree) :
    ∃ patch x y, rhs f.action = some patch ∧ patch.nodes.lookup (id-f.before.nextId) = some tag ∧
      extract g fs f.positiveId f.action.positive = some x ∧ extract g fs f.negativeId f.action.negative = some y ∧
      tree = .output f.action (id-f.before.nextId) x y := by
  simp only [extract,if_neg fresh] at hit
  obtain ⟨patch,hr,rest⟩ := Option.bind_eq_some_iff.mp hit
  simp only [guard] at rest
  split at rest <;> try contradiction
  change (extract g fs f.positiveId f.action.positive >>= fun x =>
    extract g fs f.negativeId f.action.negative >>= fun y =>
      some (.output f.action (id-f.before.nextId) x y)) = some tree at rest
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨y,hy,rest⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨patch,x,y,hr,beq_iff_eq.mp (by assumption),hx,hy,(Option.some.inj rest).symm⟩

theorem physical_of_extract (hit : extract g fs id tag = some tree) :
    FrontCopyReplay.history seed fs id tag = physical g seed tree := by
  induction fs generalizing id tag tree with
  | nil =>
    obtain ⟨_,rfl,_,index⟩ := base_input hit
    simp [FrontCopyReplay.history,physical,index]
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨keep,earlier⟩ := old_input old hit
      simpa [FrontCopyReplay.history,FrontCopyReplay.advance,old,keep] using ih earlier
    · obtain ⟨_,_,_,rule,_,hx,hy,rfl⟩ := born old hit
      simp only [FrontCopyReplay.history,FrontCopyReplay.advance,if_neg old]
      change ((rhs f.action).bind _) = _
      simp [physical,rule,ih hx,ih hy]

theorem records (hit : atNode r id tag = some tree) :
    FrontCopyReplay.records r id tag = physical r.initialNet (FrontCopySeed.seed r) tree :=
  physical_of_extract hit

/-- A surviving handle retains its causal tree, including a failed lookup. -/
theorem retained (run : Schedule.Trace (RefFire o) fs r u) (live : (id,tag) ∈ r.net.nodes)
    (away : ∀ f ∈ fs, id ≠ f.positiveId ∧ id ≠ f.negativeId) :
    atNode u id tag = atNode r id tag := by
  induction run with
  | nil => rfl
  | @cons r f s fs u edge tail ih =>
    obtain ⟨left,right⟩ := away f List.mem_cons_self
    have base := RefState.initialNet_steps (Schedule.Steps.cons ⟨f,edge⟩ .nil)
    cases edge with
    | fire pair rule =>
      rw [ih (contract_retains_node live left right) (fun e he => away e (.tail _ he))]
      simp only [frameOf] at left right
      simpa [atNode,extract,frameOf,Net.lt_nextId_of_mem live,left,right,guard] using
        congrArg (fun g => extract g r.past id tag) base

/-- Validate the tags of the compiled leaves and native slots without
    requiring any particular physical allocation or order of independent steps. -/
def feasible (g : Net Tag) : Tree → Tag → Bool
  | .input obj,tag => ((resolve g obj).map Prod.snd) == some tag
  | .output a slot x y,tag => ((rhs a).bind (fun patch => patch.nodes.lookup slot)) == some tag &&
    feasible g x a.positive && feasible g y a.negative

theorem feasible_of_extract (hit : extract g fs id tag = some tree) : feasible g tree tag = true := by
  induction fs generalizing id tag tree with
  | nil =>
    obtain ⟨_,rfl,_,index⟩ := base_input hit
    simp [feasible,index]
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · exact ih (old_input old hit).2
    · obtain ⟨_,_,_,rule,node,hx,hy,rfl⟩ := born old hit
      simp [feasible,rule,node,ih hx,ih hy]

private theorem resolved (ok : feasible g (.input obj) tag = true) :
    ∃ id, resolve g obj = some (id,tag) ∧ leaf g id tag = some obj := by
  obtain ⟨⟨id,b⟩,h,rfl⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp ok)
  exact ⟨id,h,beq_iff_eq.mp (List.find?_some (p := fun (v : Nat × Tag) => leaf g v.1 v.2 == some obj) h)⟩

theorem lambda_seed (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (ok : feasible r.initialNet (.input (.lambda path)) .lam = true) :
    physical r.initialNet (FrontCopySeed.seed r) (.input (.lambda path)) = some (.syntax (.source path)) := by
  obtain ⟨id,h,loc⟩ := resolved ok
  have input : source r.initialNet = some t := RefState.source_of_steps ct pre
  simp only [leaf,input] at loc
  change ((_ : List (Location × Addr)).lookup (.lambda id)).map Object.lambda = _ at loc
  obtain ⟨p,atLam,e⟩ := Option.map_eq_some_iff.mp loc
  cases e
  rw [RefState.initialNet_of_steps pre] at atLam
  simpa [physical,h,FrontCopySeed.seed_of_steps ct pre] using (IdentityForkPhysicalPorts.seed_lam atLam).2

/-- Decode the lexical leaf back to its actual compiler fork, including its
    two ordered groups of bound occurrences, under any intervening oracle. -/
theorem fork_origin (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (ok : feasible r.initialNet (.input (.fork owner divider)) .dupNeg = true) :
    ∃ id d, Compiler.CompiledForks.rootLookup A t id = some d ∧ d.owner = owner ∧
      (absoluteUses d true).head? = some divider ∧
      ∀ i, groups r.initialNet (.input (.fork owner divider)) i = some (absoluteUses d i) := by
  obtain ⟨id,h,name⟩ := resolved ok
  have input : source r.initialNet = some t := RefState.source_of_steps ct pre
  simp only [leaf,input] at name
  change (fork r.initialNet id >>= _) = _ at name
  obtain ⟨d,got,more⟩ := Option.bind_eq_some_iff.mp name
  obtain ⟨_,first,e⟩ := Option.bind_eq_some_iff.mp more
  cases e
  exact ⟨id,d,(SourcePlacementRecovery.fork_of_steps ct pre id).symm.trans got,rfl,first,
    fun _ => by simp [groups,group,h,got]⟩

theorem fork_seed (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (ok : feasible r.initialNet (.input (.fork owner divider)) .dupNeg = true) :
    ∃ q : GroupedRequestOrigins.Request,
      physical r.initialNet (FrontCopySeed.seed r) (.input (.fork owner divider)) = some (.fork q) ∧
      q.owner = .source owner ∧ (∀ i, groups r.initialNet (.input (.fork owner divider)) i = some (q.uses.get i)) ∧
      ∀ u ∈ q.uses.first, u ∉ q.uses.second := by
  obtain ⟨id,h,name⟩ := resolved ok
  have input : source r.initialNet = some t := RefState.source_of_steps ct pre
  simp only [leaf,input] at name
  change (fork r.initialNet id >>= _) = _ at name
  obtain ⟨origin,got,rest⟩ := Option.bind_eq_some_iff.mp name
  obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp rest
  cases e
  have lookup : Compiler.CompiledForks.rootLookup A t id = some origin :=
    (SourcePlacementRecovery.fork_of_steps ct pre id).symm.trans got
  have mem := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,lookup⟩)
  obtain ⟨q,request⟩ := Option.isSome_iff_exists.mp ((GroupedRequestMachine.rootRequest_domain ..).mpr mem)
  obtain ⟨d,eq,own,_,uses⟩ := GroupedRequestMachine.rootRequest_lexical request
  cases Option.some.inj (eq.symm.trans lookup)
  refine ⟨q,by simp [physical,h,FrontCopySeed.seed_of_steps ct pre,GroupedRequestMachine.seed,request],own,?_,?_⟩
  · intro i
    simp [groups,group,h,got,(uses i).1]
  · rw [SourceForkRequests.physical_request] at request
    obtain ⟨sourceKey,found,rfl⟩ := Option.map_eq_some_iff.mp request
    exact (SourceForkRequests.truth found).separate

/-- The lexical name determines both singleton arms on *any* compilation
    of the source, even if APP/LAPP choices give the two nets different wires. -/
theorem singleton_name (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (ok : feasible r.initialNet (.input (.fork owner divider)) .dupNeg = true)
    (left : groups r.initialNet (.input (.fork owner divider)) false = some [l])
    (right : groups r.initialNet (.input (.fork owner divider)) true = some [h]) :
    Compiler.CompiledForks.predecessor t owner divider = some l ∧ h = divider := by
  obtain ⟨id,idx,name⟩ := resolved ok
  have src : source r.initialNet = some t := RefState.source_of_steps ct pre
  simp only [leaf,src] at name
  change (fork r.initialNet id >>= _) = _ at name
  obtain ⟨d,got,more⟩ := Option.bind_eq_some_iff.mp name
  obtain ⟨_,first,e⟩ := Option.bind_eq_some_iff.mp more
  cases e
  have lookup := (SourcePlacementRecovery.fork_of_steps ct pre id).symm.trans got
  simp [groups,group,idx,got] at left right
  rw [right] at first
  cases first
  exact ⟨Compiler.CompiledForks.predecessor_of_singletons lookup left right,rfl⟩

private theorem initial_object (hit : extract g fs id tag = some (.input obj)) :
    PropagatedSocket.untouched fs id = true ∧ leaf g id tag = some obj ∧ resolve g obj = some (id,tag) := by
  induction fs with
  | nil =>
    obtain ⟨_,eq,h,i⟩ := base_input hit
    cases eq
    exact ⟨rfl,h,i⟩
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨keep,prior⟩ := old_input old hit
      obtain ⟨ok,h,i⟩ := ih prior
      exact ⟨Bool.and_eq_true_iff.mpr ⟨by simp [Ne.symm keep.1,Ne.symm keep.2],ok⟩,h,i⟩
    · obtain ⟨_,_,_,_,_,_,_,eq⟩ := born old hit
      contradiction

private theorem raw_birth {slot : Nat} (s : id - f.before.nextId = slot) (patch : rhs f.action = some net)
    (node : net.nodes.lookup slot = some tag) (layout : PropagatedSocket.frontLayout f.action slot = some (left,aux,bs)) :
    PropagatedSocket.birth f id tag b = some ⟨if left then f.positiveId else f.negativeId,
      if left then f.action.positive else f.action.negative, if left then f.negativeId else f.positiveId,
      if left then f.action.negative else f.action.positive,aux,bs.get b⟩ := by
  unfold rhs at patch
  simp [PropagatedSocket.birth,s,patch,node,layout,guard]

private theorem copies_of_tree (hit : extract g fs id tag = some tree) (computed : groups g tree b = some uses) :
    PropagatedSocket.copies (fork g) fs id tag b = some uses := by
  induction fs generalizing id tag tree b uses with
  | nil =>
    obtain ⟨obj,rfl,named,index⟩ := base_input hit
    cases obj <;> try contradiction
    rename_i owner divider
    have tagEq : tag = .dupNeg := by
      obtain ⟨t,_,rest⟩ := Option.bind_eq_some_iff.mp named
      cases tag <;> first | rfl | contradiction | simp_all [Option.map_eq_some_iff]
    subst tag
    simpa [groups,group,index,PropagatedSocket.copies,guard] using computed
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨keep,earlier⟩ := old_input old hit
      simpa [PropagatedSocket.copies,old,keep,guard] using ih earlier computed
    · obtain ⟨patch,x,y,rule,node,hx,hy,rfl⟩ := born old hit
      obtain ⟨⟨left,aux,bs⟩,layout,computed⟩ := Option.bind_eq_some_iff.mp computed
      have move := raw_birth (b := b) rfl rule node layout
      cases left
      · simpa [PropagatedSocket.copies,old,move] using ih hy computed
      · simpa [PropagatedSocket.copies,old,move] using ih hx computed

private theorem history_uses {loc : Location → Option Addr} {forks : Nat → Option Compiler.CompiledForks.Origin}
    (read : PropagatedSocket.history loc forks fs id tag b = some s) :
    PropagatedSocket.copies forks fs id tag b = some s.uses := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · simp only [PropagatedSocket.history,if_pos old] at read
      obtain ⟨_,keep,prior⟩ := Option.bind_eq_some_iff.mp read
      simp only [PropagatedSocket.copies,if_pos old,keep]
      exact ih prior
    · simp only [PropagatedSocket.history,if_neg old] at read
      obtain ⟨h,born,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,uses,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      simpa only [PropagatedSocket.copies,if_neg old,born,Option.bind_some] using uses

/-- If the direct reader recovered a focus, its use list is fixed by the
    independently evaluated causal group. -/
theorem socket_uses (hit : atNode r id tag = some tree) (grouped : groups r.initialNet tree b = some us)
    (read : PropagatedSocket.socket r id tag b = some s) : s.uses = us := by
  obtain ⟨_,_,raw⟩ := Option.bind_eq_some_iff.mp read
  exact Option.some.inj ((history_uses raw).symm.trans (copies_of_tree hit grouped))

private theorem focus_direct (input : source g = some t) (h : extract g fs id tag = some (.input obj)) :
    locatedFocus g obj tag aux = PropagatedSocket.focus (locations g t) (fork g) fs id tag aux := by
  obtain ⟨ok,_,index⟩ := initial_object h
  simp only [locatedFocus,input,index]
  simp [PropagatedSocket.focus,guard,ok,show PropagatedSocket.untouched [] id = true from rfl]

private theorem socket_of_tree (input : source g = some t) (hit : extract g fs id tag = some tree)
    (computed : socket g tree b = some s) :
    PropagatedSocket.history (locations g t) (fork g) fs id tag b = some s := by
  induction fs generalizing id tag tree with
  | nil =>
    obtain ⟨_,rfl,_⟩ := base_input hit
    contradiction
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨keep,earlier⟩ := old_input old hit
      simpa [PropagatedSocket.history,old,keep,guard] using ih earlier computed
    · obtain ⟨patch,x,y,rule,node,hx,hy,rfl⟩ := born old hit
      obtain ⟨⟨left,aux,bs⟩,layout,rest⟩ := Option.bind_eq_some_iff.mp computed
      have move := raw_birth (b := b) rfl rule node layout
      let objId := if left then f.negativeId else f.positiveId
      let objTag := if left then f.action.negative else f.action.positive
      have objTree : extract g fs objId objTag = some (if left then y else x) := by
        cases left <;> assumption
      dsimp only at rest
      generalize eq : (if left then y else x) = obj at objTree rest
      cases obj with
      | output => contradiction
      | input name =>
        obtain ⟨focus,ok,rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨uses,groups',rest⟩ := Option.bind_eq_some_iff.mp rest
        cases rest
        have located := (focus_direct (aux := aux) input objTree).symm.trans ok
        have copied := copies_of_tree hit groups'
        simp only [PropagatedSocket.copies,if_neg old,move] at copied
        simp only [PropagatedSocket.history,if_neg old,move]
        change (PropagatedSocket.focus (locations g t) (fork g) fs objId objTag aux >>= _) = _
        rw [located]
        change PropagatedSocket.copies (fork g) fs (if left then f.positiveId else f.negativeId)
          (if left then f.action.positive else f.action.negative) (bs.get b) = some uses at copied
        simp [copied]

/-- A socket reconstructed from the schedule-independent tree agrees with
    direct backward traversal of the actual producing frames and RHS wires. -/
theorem direct (hit : atNode r id tag = some tree) (computed : socket r.initialNet tree b = some s) :
    PropagatedSocket.socket r id tag b = some s := by
  cases input : r.source? with
  | some t =>
    simpa only [PropagatedSocket.socket,input,Option.bind_some] using
      socket_of_tree (g := r.initialNet) (t := t) input hit computed
  | none =>
    cases tree with
    | input => contradiction
    | output a slot x y =>
      obtain ⟨⟨l,k,bs⟩,_,more⟩ := Option.bind_eq_some_iff.mp computed
      cases obj : (if l then y else x) with
      | output => simp [obj] at more
      | input name =>
        simp only [obj] at more
        obtain ⟨_,found,_⟩ := Option.bind_eq_some_iff.mp more
        simp [locatedFocus,show source r.initialNet = none from input] at found

end S8S10.PortOrigin.SocketCausality
