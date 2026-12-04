import S8S10.DynamicBinderMeeting

namespace S8S10.PortOrigin.FrozenFanContact

open Development (Mark Marked)
open Source (Addr)
open SocketCausality (Tree atNode physical feasible)
open DynamicBinderPorts (Fork Label Window findUse)
open DynamicBinderAncestry (lamOut lappOut commOut Derives parse)
open FiniteSourceHistory (initial run step)

structure Births where
  object : Tree
  request : Tree
  fork : Tree
  app : Tree
  column : Bool
  argument : Bool

def Births.pos (s : Births) := commOut (2+s.column.toNat) (lamOut 2 s.object s.request) s.fork
def Births.neg (s : Births) := lappOut (if s.argument then 2 else 3) s.app (lamOut 3 s.object s.request)

theorem auxiliary_routes (column argument : Bool) :
    PropagatedSocket.frontLayout (actionOf .dupPos .dupNeg false) (2+column.toNat) =
      some (true,column.toNat,⟨false,true⟩) ∧
    PropagatedSocket.frontLayout (actionOf .lapp .dupNeg false) (if argument then 2 else 3) =
      some (false,(!argument).toNat,⟨false,true⟩) := by cases column <;> cases argument <;> decide

/-- The two parents of the original lambda copy and the two native output
    slots identify the contact. The fork arm and LAPP operand are recovered
    separately and need not have the same index. -/
def births (x y : Tree) : Option Births := do
  let .output _ i (.output _ _ obj req) fork := x | none
  let .output _ j app _ := y | none
  let s : Births := ⟨obj,req,fork,app,i == 3,j == 2⟩
  guard (x == s.pos && y == s.neg)
  return s

theorem births_self (s : Births) : births s.pos s.neg = some s := by
  obtain ⟨obj,req,fork,app,col,arg⟩ := s
  cases col <;> cases arg <;> simp [births,Births.pos,Births.neg,commOut,lamOut,lappOut,guard]

theorem births_exact (h : births x y = some s) : x = s.pos ∧ y = s.neg := by
  unfold births at h
  repeat' split at h <;> try contradiction
  simp only [guard] at h
  split at h <;> try contradiction
  cases h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (by assumption : (_ == _ && _ == _) = true)
  exact ⟨beq_iff_eq.mp a,beq_iff_eq.mp b⟩

private def negative (l : Label) : Option Fork := match l with
  | .fork q | .moving q => some q
  | _ => none

/-- Follow copies of the actual application through its native .copy
    outputs. The mover's selected use marks the new application occurrence. -/
def appMark (g : Net Tag) : Tree → Option Mark
  | .input (.application a) => some ⟨a,[]⟩
  | .input _ => none
  | .output a slot app mover => do
    guard (a == actionOf .lapp .dupNeg false)
    let patch ← nativeRhs false .lapp .dupNeg
    let .copy branch ← GroupedRequestOrigins.route patch false .lapp slot | none
    let f ← negative (← DynamicBinderPorts.decode g mover)
    return Lineage.inserted (f.uses.get branch) (← appMark g app)

structure Site where
  binder : Mark
  rows : Fork
  cols : Fork
  application : Mark
  column : Bool
  argument : Bool
  deriving DecidableEq, Repr

def describe (g : Net Tag) (s : Births) : Option Site := do
  let ⟨.object m,_⟩ ← parse g s.object | none
  let q ← negative (← parse g s.request).val
  let ⟨.fork z,_⟩ ← parse g s.fork | none
  return ⟨m,q,z,← appMark g s.app,s.column,s.argument⟩

private instance (r : RefState) (p n : Nat) : Decidable (HistoryOracle.LiveFan r p n) := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  infer_instance

def locate (r : RefState) (p n : Nat) : Option Site := do
  guard (decide (HistoryOracle.LiveFan r p n))
  let parents ← births (← atNode r p .dupPos) (← atNode r n .dupNeg)
  describe r.initialNet parents

theorem locate_of_births (live : HistoryOracle.LiveFan r p n) (s : Births)
    (pos : atNode r p .dupPos = some s.pos) (neg : atNode r n .dupNeg = some s.neg) :
    locate r p n = describe r.initialNet s := by simp [locate,live,pos,neg,births_self,guard]

/-- Every scheduling delay which leaves these principals waiting preserves
    the entire source descriptor, including the operand and its copy marks. -/
theorem delay (path : Schedule.Trace (RefFire o) fs r u)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (p,n))
    (wf : r.net.WellFormed nativeSignature boundary) (live : HistoryOracle.LiveFan r p n) :
    locate u p n = locate r p n := by
  obtain ⟨active,_,away,_⟩ := PropagatedSocket.delay path skip wf live
  have pos := SocketCausality.retained path live.2.1
    (fun f hf => ⟨(away f hf).1,(away f hf).2.1⟩)
  have neg := SocketCausality.retained path live.2.2.1
    (fun f hf => ⟨(away f hf).2.2.1,(away f hf).2.2.2⟩)
  simp only [locate,active,live,decide_true,guard,pos,neg,RefState.initialNet_steps path.steps]

private theorem actual (hit : locate r p n = some s) :
    HistoryOracle.LiveFan r p n ∧ ∃ b, atNode r p .dupPos = some b.pos ∧
      atNode r n .dupNeg = some b.neg ∧ describe r.initialNet b = some s := by
  unfold locate at hit
  by_cases live : HistoryOracle.LiveFan r p n
  · obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨y,hy,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨b,route,ports⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨rfl,rfl⟩ := births_exact route
    exact ⟨live,b,hx,hy,ports⟩
  · obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp hit
    simp [live,guard] at h

/-- Identify the LAPP child in the current marked body and independently
    look up the chosen fork use. Only a variable at that child can witness
    this fragment. Resolve its de Bruijn owner in the whole beta successor. -/
def Site.cell (d : Site) (s : Marked) (i j : Bool) : Option (List (Mark × Mark)) := do
  guard (d.rows.uses.first != d.rows.uses.second)
  let c ← DynamicBinderContact.discover s d.binder d.rows d.cols
  let w := c.window
  let app ← SourceMarkWords.address? w.inner (SourceMarkWords.code d.application)
  let inside := app ++ [if d.argument then .arg else .fn]
  let x ← findUse w.inner (d.cols.uses.get d.column)
  guard (inside == x)
  let v ← findUse w.body (d.rows.uses.get i)
  let z ← findUse w.body (d.rows.uses.get j)
  let u ← step s c.cut
  let occurrence := (c.cut ++ (v ++ c.owner)) ++ .body :: inside
  let binder := c.cut ++ (z ++ c.owner)
  if Source.binderAt u.erase occurrence == some binder then
    return [(← RepeatedSource.markAt u occurrence,← RepeatedSource.markAt u binder)]
  else return []

def Site.wire (d : Site) (i : Bool) : Mark × Mark :=
  let use := d.rows.uses.get i
  (Lineage.inserted use (d.cols.uses.get d.column),Lineage.inserted use d.binder)

/-- A defined cell reports exactly its dynamic variable and lexical owner.
    This is independent of the particular source history exposing the event. -/
theorem cell_value {d : Site} (h : d.cell s i j = some ws) :
    ws = if i = j then [d.wire i] else [] := by
  unfold Site.cell at h
  obtain ⟨_,distinct,h⟩ := Option.bind_eq_some_iff.mp h
  have apart : d.rows.uses.first ≠ d.rows.uses.second := by
    intro eq
    simp [eq,guard] at distinct
  obtain ⟨c,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨app,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨inside,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,test,h⟩ := Option.bind_eq_some_iff.mp h
  have child : app ++ [if d.argument then Branch.arg else .fn] = inside := by
    by_cases eq : app ++ [if d.argument then Branch.arg else .fn] = inside
    · exact eq
    · simp [guard,eq] at test
  rw [child] at h
  obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,fire,h⟩ := Option.bind_eq_some_iff.mp h
  have owns : CopiedSourceBinder.Owns c.window.arg.erase c.owner inside :=
    ⟨_,by rw [CompiledIdentityWindows.erased_subtree,c.window.binder]; rfl,(DynamicBinderPorts.found_use hx).2⟩
  have lex := SourceEventCells.lexical fire c.window.redex owns
    (DynamicBinderPorts.found_use hv).2 (DynamicBinderPorts.found_use hz).2
  by_cases branches : i = j
  · subst j
    obtain rfl := Option.some.inj (hv.symm.trans hz)
    obtain ⟨leaf,owner⟩ := c.window.marks fire hv hx
    have bound := lex.mpr rfl
    simp only [List.append_assoc] at bound leaf owner
    simpa [List.append_assoc,bound,leaf,owner,Site.wire] using h.symm
  · have diff : v ≠ z := by
      rintro rfl
      have eq := Option.some.inj ((DynamicBinderPorts.found_use hv).1.symm.trans (DynamicBinderPorts.found_use hz).1)
      cases i <;> cases j <;> first | exact branches rfl | exact apart eq | exact apart eq.symm
    have unbound := mt lex.mp diff
    simp only [List.append_assoc] at unbound
    simpa [List.append_assoc,branches,unbound] using h.symm

theorem choice {d : Site} (total : ∀ i j, (d.cell s i j).isSome = true) :
    BindingChoice.select (d.cell s) = some true := by
  apply BindingChoice.select_by_occupancy true total
  intro i j
  obtain ⟨ws,atCell⟩ := Option.isSome_iff_exists.mp (total i j)
  rw [BindingChoice.binding,atCell,cell_value atCell,Patch.supports_ann]
  cases i <;> cases j <;> simp

def query (r : RefState) (p n : Nat) (moves : List Addr) := do
  let d ← locate r p n
  let t ← r.source?
  let s ← run (initial t) moves
  BindingChoice.select (d.cell s)

private theorem front_lam (h : Derives g tree l) (eq : l = .front m f) :
    ∃ obj req, tree = lamOut 2 obj req := by
  cases h <;> try contradiction
  case binder => exact ⟨_,_,rfl⟩
  case copyFork _ k _ _ => cases k <;> contradiction

theorem exclusive (hit : locate r p n = some d) : DynamicBinderMeeting.locate r p n = none := by
  obtain ⟨_,b,hx,_,_⟩ := actual hit
  cases other : DynamicBinderMeeting.locate r p n with
  | none => rfl
  | some e =>
    obtain ⟨tree,atTree,derived⟩ := (DynamicBinderMeeting.locate_iff.mp other).positive
    obtain ⟨obj,req,origin⟩ := front_lam derived rfl
    have eq := (Option.some.inj (hx.symm.trans atTree)).trans origin
    cases (Tree.output.inj eq).1

theorem query_hit (hit : query r p n moves = some d) :
    ∃ site t s, locate r p n = some site ∧ r.source? = some t ∧ run (initial t) moves = some s ∧
      (∀ i j, site.cell s i j = some (if i = j then [site.wire i] else [])) ∧ d = true := by
  obtain ⟨site,found,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨t,src,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨s,legal,rest⟩ := Option.bind_eq_some_iff.mp rest
  have total := ((BindingChoice.select_eq_some_iff ..).mp rest).1
  refine ⟨site,t,s,found,src,legal,?_,Option.some.inj (rest.symm.trans (choice total))⟩
  intro i j
  obtain ⟨ws,ok⟩ := Option.isSome_iff_exists.mp (total i j)
  exact ok.trans (congrArg some (cell_value ok))

private theorem negative_derives (der : Derives g tree l) (ok : negative l = some q) :
    ∃ k, Derives g tree (.negative k q) := by
  cases l <;> cases ok
  · exact ⟨false,der⟩
  · exact ⟨true,der⟩

/-- The two actual records carry the same moving request because their
    fronts inherit opposite outputs of one lambda spread. The application
    and its current copy history are checked separately in the source cell. -/
theorem physical_choice (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some d) : HistoryOracle.LiveFan r p n ∧ FrontCopyFanHistory.compareRequests r p n = true := by
  obtain ⟨live,b,hx,hy,info⟩ := actual hit
  obtain ⟨obj,req,fork,app,col,arg⟩ := b
  unfold describe at info
  obtain ⟨⟨ol,do_⟩,_,info⟩ := Option.bind_eq_some_iff.mp info
  cases ol <;> try contradiction
  obtain ⟨⟨rl,dr⟩,_,info⟩ := Option.bind_eq_some_iff.mp info
  obtain ⟨q,atReq,info⟩ := Option.bind_eq_some_iff.mp info
  obtain ⟨⟨fl,df⟩,_,info⟩ := Option.bind_eq_some_iff.mp info
  cases fl <;> try contradiction
  obtain ⟨moving,der⟩ := negative_derives dr atReq
  have valid := SocketCausality.feasible_of_extract hx
  have positive := DynamicBinderAncestry.inputs valid
  obtain ⟨z,forkRec,_⟩ := DynamicBinderAncestry.physical_models ct pre df positive.2
  have objOk := (DynamicBinderAncestry.inputs positive.1).1
  have reqOk := (DynamicBinderAncestry.inputs positive.1).2
  obtain ⟨objH,objRec,_⟩ := DynamicBinderAncestry.physical_models ct pre do_ objOk
  have negM := DynamicBinderAncestry.physical_models ct pre der ((DynamicBinderAncestry.negative_tag ..) ▸ reqOk)
  refine ⟨live,?_⟩
  rw [FrontCopyFanHistory.compare_eq ct pre live,FrontCopyReplay.oracle,SocketCausality.records hx,SocketCausality.records hy]
  cases moving <;> obtain ⟨reqH,more⟩ := negM
  · obtain ⟨reqRec,_⟩ := more
    cases col <;> cases arg <;> simp only [Births.pos,Births.neg,commOut,lamOut,lappOut,physical,objRec,reqRec,forkRec]
      <;> change (reqH.owner == reqH.owner && reqH.cut == reqH.cut) = true <;> simp
  · obtain ⟨anchor,reqRec,_⟩ := more
    cases col <;> cases arg <;> simp only [Births.pos,Births.neg,commOut,lamOut,lappOut,physical,objRec,reqRec,forkRec]
      <;> change (reqH.owner == reqH.owner && reqH.cut == reqH.cut) = true <;> simp

end S8S10.PortOrigin.FrozenFanContact
