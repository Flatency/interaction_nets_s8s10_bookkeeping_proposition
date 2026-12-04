import S8S10.LastCopyCollision
import S8S10.SourceTableSearch

namespace S8S10.PortOrigin.LastCopyEagerContact

open FrontCopyFanHistory (compareRequests)
open LastCopyCollision (source)

open SocketCausality (Tree)
open DynamicBinderAncestry (commOut lamOut)
open DynamicBinderPorts (Fork Label)
open Development (Mark Marked)
open Source (Addr)
open HistoryOracle (LiveFan)
open ProducerBindingTransport (key)

private def appOut (slot : Nat) (mover obj : Tree) := Tree.output (actionOf .dupPos .app false) slot mover obj

inductive Contact | bodyReturn | argument deriving DecidableEq, Repr

structure Births where
  object : Tree
  request : Tree
  fork : Tree
  app : Tree

def Births.pos (s : Births) : Contact → Tree
  | .bodyReturn => appOut 3 (commOut 2 (lamOut 2 s.object s.request) s.fork) s.app
  | .argument => commOut 3 (lamOut 2 s.object s.request) s.fork

def Births.neg (s : Births) : Contact → Tree
  | .bodyReturn => lamOut 3 s.object s.request
  | .argument => appOut 2 (commOut 2 (lamOut 2 s.object s.request) s.fork) s.app

private def sourceFork : Label → Option Fork
  | .fork q | .moving q | .front _ q => some q
  | _ => none

/-- A moving front inherits its branch through the actual native RHS.
    A decoded source fork supplies the complete dynamic mark at its use. -/
def useAt (g : Net Tag) : Tree → Bool → Option Mark
  | .input obj,b => do
    return (← sourceFork (← DynamicBinderPorts.decode g (.input obj))).uses.get b
  | .output a slot x y,b =>
    (do return (← sourceFork (← DynamicBinderPorts.decode g (.output a slot x y))).uses.get b) <|> do
      let (left,_,order) ← PropagatedSocket.frontLayout a slot
      if left then useAt g x (order.get b) else useAt g y (order.get b)

/-- Read an APP copy through its generating slot and the actual branch
    of the fan that copied it. -/
def appMark (g : Net Tag) : Tree → Option Mark
  | .input (.application a) => some ⟨a,[]⟩
  | .input _ => none
  | .output a slot mover obj => do
    guard (a == actionOf .dupPos .app false)
    let rhs ← nativeRhs false .dupPos .app
    let .copy b ← GroupedRequestOrigins.route rhs true .app slot | none
    return Lineage.inserted (← useAt g mover b) (← appMark g obj)

structure Description where
  binder : Mark
  rows : Fork
  cols : Fork
  app : Mark
  deriving DecidableEq, Repr

def describe (g : Net Tag) (s : Births) : Option Description := do
  let ⟨.object binder,_⟩ ← DynamicBinderAncestry.parse g s.object | none
  let req ← DynamicBinderAncestry.parse g s.request
  let rows ← (match req.val with | .fork q | .moving q => some q | _ => none)
  let ⟨.fork cols,_⟩ ← DynamicBinderAncestry.parse g s.fork | none
  return ⟨binder,rows,cols,← appMark g s.app⟩

/-- Require the copied APP at the root of the actual lambda body. The
    argument auxiliary sees its bound operand. The return auxiliary sees
    the function, then the operand. Each probe searches the marked source,
    performs the discovered beta step and checks the successor binder. -/
def cell (d : Description) (c : Contact) (s : Marked) : FanJointWitness.Cells := fun i j => do
  let cut ← DynamicBinderContact.discover s d.binder d.rows d.cols
  guard (RepeatedSource.markAt cut.window.inner [] == some d.app)
  let atChild (b : Bool) := (FrozenFanContact.Site.mk d.binder d.rows d.cols d.app b b).cell s i j
  match c with
  | .argument => atChild true
  | .bodyReturn => return (← atChild false) ++ (← atChild true)

private def candidate (c : Contact) (x y : Tree) : Option Births :=
  match c,x,y with
    | .bodyReturn,.output _ _ (.output _ _ (.output _ _ obj req) fork) app,_ => some ⟨obj,req,fork,app⟩
    | .argument,.output _ _ (.output _ _ obj req) fork,.output _ _ _ app => some ⟨obj,req,fork,app⟩
    | _,_,_ => none

def births (c : Contact) (x y : Tree) : Option Births := do
  let candidate ← candidate c x y
  guard (x == candidate.pos c && y == candidate.neg c)
  return candidate

private instance (r : RefState) (p n : Nat) : Decidable (LiveFan r p n) := by
  unfold LiveFan ActiveAt Net.HasWire
  infer_instance

def locate (r : RefState) (p n : Nat) : Option (Contact × Description) := do
  guard (decide (LiveFan r p n))
  let (x,y) ← key r p n
  let c := match x with
    | .output a _ _ _ => if a.negative == .app then Contact.bodyReturn else .argument
    | _ => .argument
  return (c,← describe r.initialNet (← births c x y))

private theorem births_exact (h : births c x y = some s) : x = s.pos c ∧ y = s.neg c := by
  unfold births at h
  obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard] at h
  split at h <;> try contradiction
  cases h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (by assumption : (_ == _ && _ == _) = true)
  exact ⟨beq_iff_eq.mp a,beq_iff_eq.mp b⟩

theorem located (hit : locate r p n = some (c,d)) :
    LiveFan r p n ∧ ∃ s, SocketCausality.atNode r p .dupPos = some (s.pos c) ∧
      SocketCausality.atNode r n .dupNeg = some (s.neg c) ∧ describe r.initialNet s = some d := by
  unfold locate at hit
  obtain ⟨_,g,hit⟩ := Option.bind_eq_some_iff.mp hit
  have live : LiveFan r p n := by
    by_cases ok : LiveFan r p n
    · exact ok
    · simp [guard,ok] at g
  obtain ⟨⟨x,y⟩,k,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨s,h,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨d',read,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  obtain ⟨px,ny⟩ := ProducerBindingTransport.key_iff.mp k
  obtain ⟨left,right⟩ := births_exact h
  exact ⟨live,s,px.trans (congrArg some left),ny.trans (congrArg some right),read⟩

theorem physical_choice (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some (c,d)) : compareRequests r p n = true := by
  obtain ⟨live,s,hx,hy,info⟩ := located hit
  unfold describe at info
  obtain ⟨⟨ol,obj⟩,_,info⟩ := Option.bind_eq_some_iff.mp info
  cases ol <;> try contradiction
  obtain ⟨⟨rl,req⟩,_,info⟩ := Option.bind_eq_some_iff.mp info
  obtain ⟨q,atReq,info⟩ := Option.bind_eq_some_iff.mp info
  obtain ⟨⟨fl,fork⟩,_,info⟩ := Option.bind_eq_some_iff.mp info
  cases fl <;> try contradiction
  have neg : ∃ b, DynamicBinderAncestry.Derives r.initialNet s.request (.negative b q) := by
    cases rl <;> cases atReq
    · exact ⟨false,req⟩
    · exact ⟨true,req⟩
  obtain ⟨moving,der⟩ := neg
  have feasible : SocketCausality.feasible r.initialNet (lamOut 2 s.object s.request) .dupPos = true ∧
      SocketCausality.feasible r.initialNet s.fork .dupNeg = true := by
    cases c with
    | argument => exact DynamicBinderAncestry.inputs (SocketCausality.feasible_of_extract hx)
    | bodyReturn =>
      exact DynamicBinderAncestry.inputs (DynamicBinderAncestry.inputs (SocketCausality.feasible_of_extract hx)).1
  obtain ⟨_,forkRec,_⟩ := DynamicBinderAncestry.physical_models ct pre fork feasible.2
  obtain ⟨_,objRec,_⟩ := DynamicBinderAncestry.physical_models ct pre obj (DynamicBinderAncestry.inputs feasible.1).1
  have model := DynamicBinderAncestry.physical_models ct pre der
    ((DynamicBinderAncestry.negative_tag ..) ▸ (DynamicBinderAncestry.inputs feasible.1).2)
  rw [FrontCopyFanHistory.compare_eq ct pre live,FrontCopyReplay.oracle,SocketCausality.records hx,SocketCausality.records hy]
  cases moving <;> obtain ⟨reqH,more⟩ := model
  · obtain ⟨reqRec,_⟩ := more
    cases c <;> simp only [Births.pos,Births.neg,commOut,lamOut,appOut,SocketCausality.physical,objRec,reqRec,forkRec]
      <;> change (reqH.owner == reqH.owner && reqH.cut == reqH.cut) = true <;> simp
  · obtain ⟨anchor,reqRec,_⟩ := more
    cases c <;> simp only [Births.pos,Births.neg,commOut,lamOut,appOut,SocketCausality.physical,objRec,reqRec,forkRec]
      <;> change (reqH.owner == reqH.owner && reqH.cut == reqH.cut) = true <;> simp

def witnesses (d : Description) (c : Contact) (i : Bool) : List (Mark × Mark) :=
  let wire (b : Bool) := (FrozenFanContact.Site.mk d.binder d.rows d.cols d.app b b).wire i
  match c with
  | .argument => [wire true]
  | .bodyReturn => [wire false,wire true]

theorem cell_value (h : cell d c s i j = some ws) : ws = if i = j then witnesses d c i else [] := by
  unfold cell at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases c with
  | argument => exact FrozenFanContact.cell_value h
  | bodyReturn =>
    obtain ⟨_,left,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,right,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp only [FrozenFanContact.cell_value left,FrozenFanContact.cell_value right]
    by_cases eq : i = j <;> simp [witnesses,eq]

theorem choice (total : ∀ i j, (cell d c s i j).isSome = true) : BindingChoice.select (cell d c s) = some true := by
  apply BindingChoice.select_by_occupancy true total
  intro i j
  obtain ⟨ws,read⟩ := Option.isSome_iff_exists.mp (total i j)
  rw [BindingChoice.binding,read,cell_value read,Patch.supports_ann]
  cases c <;> cases i <;> cases j <;> simp [witnesses]

def Read : SourceTableSemantics.Reader := fun t r p n xs rows =>
  ∃ c d s, locate r p n = some (c,d) ∧ FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some s ∧
    (∀ i j, (cell d c s i j).isSome = true) ∧ rows = cell d c s

theorem compatible : SourceTableSemantics.Compatible Read where
  agrees := by
    rintro A t k r p n xs rows b ct pre ⟨c,d,s,found,_,all,rfl⟩ picked
    exact (physical_choice ct pre found).trans (Option.some.inj ((choice all).symm.trans picked))
  named := by
    rintro A t k r p n xs rows b ct pre ⟨c,d,s,found,_,_,_⟩ _
    obtain ⟨_,_,px,ny,_⟩ := located found
    simp [key,px,ny]
  transport := by
    rintro A t k j r u p n a b xs rows ct pre other live there pos neg ⟨c,d,s,found,rest⟩
    refine ⟨c,d,s,?_,rest⟩
    simpa only [locate,key,live,there,decide_true,pos,neg,RefState.initialNet_of_steps pre,
      RefState.initialNet_of_steps other] using found

private def lookup (m : Nat) (r : RefState) (p n : Nat) : Option Bool := do
  let (c,d) ← locate r p n
  let t ← r.source?
  let xs ← FiniteSourceHistory.findScript (fun s => (BindingChoice.select (cell d c s)).isSome) m
    (FiniteSourceHistory.initial t)
  let s ← FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs
  BindingChoice.select (cell d c s)

def search : SourceTableSearch.Search Read where
  lookup := lookup
  exact_iff := by
    intro A t k r p n b m ct pre
    have src := RefState.source_of_steps ct pre
    constructor
    · intro found
      obtain ⟨⟨c,d⟩,loc,found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨t',atSrc,found⟩ := Option.bind_eq_some_iff.mp found
      cases Option.some.inj (atSrc.symm.trans src)
      obtain ⟨xs,script,found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨s,run,pick⟩ := Option.bind_eq_some_iff.mp found
      exact ⟨xs,_,(FiniteSourceHistory.findScript_sound script).1,
        ⟨c,d,s,loc,run,((BindingChoice.select_eq_some_iff ..).mp pick).1,rfl⟩,pick⟩
    · rintro ⟨xs,rows,len,⟨c,d,s,loc,run,all,rfl⟩,pick⟩
      obtain rfl := Option.some.inj (pick.symm.trans (choice all))
      obtain ⟨ys,found⟩ := Option.isSome_iff_exists.mp (FiniteSourceHistory.findScript_complete
        (test := fun s => (BindingChoice.select (cell d c s)).isSome) len run
        (Option.isSome_iff_exists.mpr ⟨_,pick⟩))
      obtain ⟨_,v,legal,hit⟩ := FiniteSourceHistory.findScript_sound found
      obtain ⟨bit,sel⟩ := Option.isSome_iff_exists.mp hit
      have ann := choice ((BindingChoice.select_eq_some_iff ..).mp sel).1
      simp [lookup,loc,src,found,legal,ann]

def extended := SourceTableSemantics.union SourceBindingAgreement.Read Read

theorem extended_compatible : SourceTableSemantics.Compatible extended := SourceReadJoin.compatible.union compatible

private def previous : SourceTableSearch.Search SourceBindingAgreement.Read :=
  ⟨SingleIdentityScheduleAudit.lookup,SourceReadMachine.bounded_iff⟩

def extendedSearch : SourceTableSearch.Search extended := previous.union search SourceReadJoin.compatible compatible

private theorem front_shape (der : DynamicBinderAncestry.Derives g x l) (eq : l = .front m q) :
    ∃ a b, x = lamOut 2 a b := by
  cases der <;> try contradiction
  case binder => exact ⟨_,_,rfl⟩
  case copyFork _ k _ _ => cases k <;> contradiction

/-- The prior reader misses these producer shapes at every source budget:
    its lambda fronts use a different positive action and its frozen fronts
    require a LAPP producer on the negative side. -/
theorem prior_excluded (hit : locate r p n = some (c,d)) : ¬ SourceBindingAgreement.Read t r p n xs rows := by
  obtain ⟨_,s,px,ny,_⟩ := located hit
  rintro ⟨site,found,_⟩
  cases site with
  | dynamic other =>
    obtain ⟨x,h,der⟩ := (DynamicBinderMeeting.locate_iff.mp found).positive
    obtain ⟨a,b,rfl⟩ := front_shape der rfl
    have eq := Option.some.inj (px.symm.trans h)
    cases c <;> cases (Tree.output.inj eq).1
  | identity other =>
    obtain ⟨_,a,b,h,_,_⟩ := GeneralIdentityBindings.locate_iff.mp found
    have eq := Option.some.inj (px.symm.trans h)
    cases c <;> cases (Tree.output.inj eq).1
  | frozen other =>
    change FrozenFanContact.locate r p n = some other at found
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨y,h,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨parents,route,_⟩ := Option.bind_eq_some_iff.mp found
    have eq := (Option.some.inj (ny.symm.trans h)).trans (FrozenFanContact.births_exact route).2
    cases c <;> cases (Tree.output.inj eq).1

theorem extended_coherent : SourceTableReference.Coherent extended := by
  rintro t r p n a b live ⟨xs,one,old | fresh,pick⟩ ⟨ys,two,prior | app,sel⟩
  · exact Option.some.inj (pick.symm.trans ((SourceBindingAgreement.same_choice rfl live live rfl rfl old prior).trans sel))
  · obtain ⟨_,_,_,hit,_⟩ := app
    exact False.elim (prior_excluded hit old)
  · obtain ⟨_,_,_,hit,_⟩ := fresh
    exact False.elim (prior_excluded hit prior)
  · obtain ⟨_,_,_,_,_,l,rfl⟩ := fresh
    obtain ⟨_,_,_,_,_,h,rfl⟩ := app
    exact Option.some.inj (pick.symm.trans ((choice l).trans ((choice h).symm.trans sel)))

/-- Auxiliary and branch order as returned by the native patch decoder. -/
theorem native_routes :
    PropagatedSocket.frontLayout (actionOf .dupPos .app false) 3 = some (true,1,⟨false,true⟩) ∧
    PropagatedSocket.frontLayout (actionOf .dupPos .app false) 2 = some (true,0,⟨false,true⟩) ∧
    PropagatedSocket.frontLayout (actionOf .lam .dupNeg false) 3 = some (false,1,⟨false,true⟩) ∧
    PropagatedSocket.frontLayout (actionOf .dupPos .dupNeg false) 3 = some (true,1,⟨false,true⟩) := by decide

def state (n : Nat) := Nat.repeat (ReferenceDriver.tick compareRequests) n (refInit (fun _ => true) source)

/-- At the all-APP frontiers the two indicated pairs are waiting together.
    The second frontier spreads an APP that is itself a copy. -/
def frontier (later : Bool) := state (if later then 13 else 5)

def ids (later : Bool) : Contact → Nat × Nat
  | .bodyReturn => if later then (38,27) else (21,13)
  | .argument => if later then (34,37) else (17,20)

def script (later : Bool) : List Addr := if later then [[]] else []

private def outerUse (i : Bool) : Addr := if i then [.fn,.body,.arg,.body] else [.fn,.body,.fn]
private def innerUse (i : Bool) : Addr := [.arg,.body,if i then .arg else .fn]

def expected (later : Bool) (c : Contact) (i : Bool) : List (Mark × Mark) :=
  let history := if later then [outerUse false,innerUse i,outerUse true] else [outerUse i]
  let wire (j : Bool) : Mark × Mark := (⟨innerUse j,history⟩,⟨[.arg],history⟩)
  match c with
  | .argument => [wire true]
  | .bodyReturn => [wire false,wire true]

set_option maxRecDepth 100000

private def desc (later : Bool) (c : Contact) :=
  ((locate (frontier later) (ids later c).1 (ids later c).2).get (by cases later <;> cases c <;> decide +kernel)).2

private theorem found (later : Bool) (c : Contact) :
    locate (frontier later) (ids later c).1 (ids later c).2 = some (c,desc later c) := by
  cases later <;> cases c <;> decide +kernel

private def snapshot (later : Bool) := (FiniteSourceHistory.run (FiniteSourceHistory.initial source)
  (script later)).get (by cases later <;> decide)

theorem windows (later : Bool) (c : Contact) :
    ∃ rows, Read source (frontier later) (ids later c).1 (ids later c).2 (script later) rows ∧
      (∀ i j, rows i j = some (if i = j then expected later c i else [])) ∧
      BindingChoice.select rows = some true := by
  have cells (i j : Bool) : cell (desc later c) c (snapshot later) i j =
      some (if i = j then expected later c i else []) := by
    cases later <;> cases c <;> cases i <;> cases j <;> decide +kernel
  have total (i j : Bool) := show (cell (desc later c) c (snapshot later) i j).isSome = true by simp [cells]
  exact ⟨_,⟨c,desc later c,snapshot later,found later c,(Option.some_get _).symm,total,rfl⟩,cells,choice total⟩

theorem previous_gap (later : Bool) (c : Contact) (xs : List Addr) :
    ¬ SourceBindingAgreement.Read source (frontier later) (ids later c).1 (ids later c).2 xs rows :=
  prior_excluded (found later c)

/-- The first-generation APP contacts also admit the direct half-port
    traversal back to compiler syntax. Both sides name the same focus and
    the same original substituting variable independently. -/
theorem original_sockets (c : Contact) (b : Bool) :
    let focus : Addr := match c with | .bodyReturn => [.arg,.body] | .argument => [.arg,.body,.arg]
    let pin : PropagatedSocket.Socket := ⟨[focus],[outerUse b]⟩
    PropagatedSocket.socket (frontier false) (ids false c).1 .dupPos b = some pin ∧
    PropagatedSocket.socket (frontier false) (ids false c).2 .dupNeg b = some pin := by
  cases c <;> cases b <;> decide +kernel

/-- In the second generation the input-only socket traversal ends at a
    copied object. The APP copy-slot decoder used by `windows` follows its
    inherited use mark through this additional generation. -/
theorem copied_sockets (c : Contact) (b : Bool) :
    PropagatedSocket.socket (frontier true) (ids true c).1 .dupPos b = none ∧
    PropagatedSocket.socket (frontier true) (ids true c).2 .dupNeg b = none := by
  cases c <;> cases b <;> decide +kernel

end S8S10.PortOrigin.LastCopyEagerContact
