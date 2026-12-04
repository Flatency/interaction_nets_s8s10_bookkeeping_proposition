import S8S10.DynamicBinderSearch
import S8S10.GeneralLambdaSiblings

namespace S8S10.PortOrigin.GeneralIdentityBindings

open Development (Mark Marked)
open Source (Addr binderAt)
open DynamicBinderPorts (Fork findUse found_use under)
open DynamicBinderAncestry (lamOut parse Derives)
open FiniteSourceHistory (step run initial addresses)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open SocketCausality (Tree atNode physical)
open HistoryOracle (LiveFan)
open FrontCopyFanHistory (compareRequests)

structure Description where
  object : Mark
  request : Fork
  deriving DecidableEq, Repr

/-- The labels come from the lambda and request producer trees before their
    interaction. This also admits lambda copies and requests copied by COMM. -/
def describe (g : Net Tag) (x y : Tree) : Option Description := do
  let obj ← parse g x
  let req ← parse g y
  match obj.val,req.val with
  | .object m,.fork f | .object m,.moving f => some ⟨m,f⟩
  | _,_ => none

private theorem described (hit : describe g x y = some d) :
    Derives g x (.object d.object) ∧ ∃ moving, Derives g y (.negative moving d.request) := by
  obtain ⟨⟨obj,ox⟩,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨req,ry⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases obj <;> cases req <;> cases rest
  · exact ⟨ox,false,ry⟩
  · exact ⟨ox,true,ry⟩

private def parents (x y : Tree) : Option (Tree × Tree) :=
  match x with
  | .input _ => none
  | .output a i obj req =>
    if a = actionOf .lam .dupNeg false ∧ i = 2 ∧ y = lamOut 3 obj req then some (obj,req) else none

private theorem parents_hit (h : parents x y = some pair) :
    x = lamOut 2 pair.1 pair.2 ∧ y = lamOut 3 pair.1 pair.2 := by
  cases x with
  | input => cases h
  | output a s obj req =>
    simp only [parents] at h
    split at h <;> cases h
    obtain ⟨rfl,rfl,rfl⟩ := (by assumption : a = _ ∧ s = 2 ∧ y = _)
    exact ⟨rfl,rfl⟩

private instance (r p n) : Decidable (LiveFan r p n) := by
  unfold LiveFan ActiveAt Net.HasWire
  infer_instance

def locate (r : RefState) (p n : Nat) : Option Description := do
  guard (decide (LiveFan r p n))
  let pair ← parents (← atNode r p .dupPos) (← atNode r n .dupNeg)
  describe r.initialNet pair.1 pair.2

theorem locate_iff : locate r p n = some d ↔ LiveFan r p n ∧ ∃ obj req,
    atNode r p .dupPos = some (lamOut 2 obj req) ∧ atNode r n .dupNeg = some (lamOut 3 obj req) ∧
    describe r.initialNet obj req = some d := by
  constructor
  · intro h
    obtain ⟨_,yes,rest⟩ := Option.bind_eq_some_iff.mp h
    have live : LiveFan r p n := by
      by_cases active : LiveFan r p n
      · exact active
      · simp [active,guard,failure] at yes
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨y,hy,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨pair,found,out⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨rfl,rfl⟩ := parents_hit found
    exact ⟨live,pair.1,pair.2,hx,hy,out⟩
  · rintro ⟨live,obj,req,px,nx,h⟩
    simpa [locate,live,guard,px,nx,parents,lamOut] using h

/-- Both ordered parents were present at one actual spread in this schedule.
    Its two output handles survive from that frame up to the queried site. -/
theorem birth (pre : Schedule.Steps (RefStep o) k ⟨g,[]⟩ r) (found : locate r p n = some d) :
    ∃ x y, Nonempty (GeneralLambdaSiblings.Birth o g r p n x y) ∧
      describe r.initialNet x y = some d := by
  obtain ⟨_,x,y,px,nx,info⟩ := locate_iff.mp found
  exact ⟨x,y,GeneralLambdaSiblings.native pre px nx,info⟩

/-- The two actual records carry the same physical request, independently
    of the term currently visible to a source script. -/
theorem physical_ann (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (found : locate r p n = some d) : compareRequests r p n = true := by
  obtain ⟨live,x,y,px,nx,info⟩ := locate_iff.mp found
  obtain ⟨obj,mode,req⟩ := described info
  have ok := DynamicBinderAncestry.inputs (SocketCausality.feasible_of_extract px)
  obtain ⟨oh,objRec,_⟩ := DynamicBinderAncestry.physical_models closed pre obj ok.1
  have neg := DynamicBinderAncestry.physical_models closed pre req ((DynamicBinderAncestry.negative_tag ..) ▸ ok.2)
  rw [FrontCopyFanHistory.compare_eq closed pre live,FrontCopyReplay.oracle,
    SocketCausality.records px,SocketCausality.records nx]
  cases mode <;> obtain ⟨q,more⟩ := neg
  · obtain ⟨rq,_⟩ := more
    simp only [lamOut,physical,objRec,rq]
    change (q.owner == q.owner && q.cut == q.cut) = true
    simp
  · obtain ⟨_,rq,_⟩ := more
    simp only [lamOut,physical,objRec,rq]
    change (q.owner == q.owner && q.cut == q.cut) = true
    simp

/-- A beta window in the current marked syntax. The argument can contain
    the copied identity at any depth. Each arm resolves its own use mark. -/
structure Window (d : Description) (s : Marked) (cut : Addr) where
  appMark : Mark
  body : Marked
  arg : Marked
  owner : Addr
  leaf : Mark
  uses : Branches Addr
  redex : subtree s cut = some (.app appMark (.lam d.request.owner body) arg)
  identity : subtree arg owner = some (.lam d.object (.var leaf 0))
  left : findUse body d.request.uses.first = some uses.first
  right : findUse body d.request.uses.second = some uses.second
  apart : uses.first ≠ uses.second

def expose (d : Description) (s : Marked) (cut : Addr) : Option (Window d s cut) :=
  match red : subtree s cut with
  | some (.app am (.lam m b) a) =>
    if same : m = d.request.owner then (addresses a).findSome? fun owner =>
      match obj : subtree a owner with
      | some (.lam target (.var v 0)) =>
        if ok : target = d.object then
          match l : findUse b d.request.uses.first, r : findUse b d.request.uses.second with
          | some left,some right =>
            if sep : left ≠ right then
              some ⟨am,b,a,owner,v,⟨left,right⟩,same ▸ red,ok ▸ obj,l,r,sep⟩
            else none
          | _,_ => none
        else none
      | _ => none
    else none
  | _ => none

private theorem row (w : Window d s cut) (i : Bool) :
    findUse w.body (d.request.uses.get i) = some (w.uses.get i) := by
  cases i
  · exact w.left
  · exact w.right

private theorem arm_eq (w : Window d s cut) (i j : Bool) :
    w.uses.get i = w.uses.get j ↔ i = j := by
  cases i <;> cases j <;> simp [Branches.get,w.apart,Ne.symm w.apart]

/-- Compare the lexical owner of the column's variable with the row's
    candidate binder. Both copy marks are read back from the whole successor. -/
def Window.cell (w : Window d s cut) (u : Marked) (i j : Bool) : Option (List (Mark × Mark)) := do
  let owner := cut ++ (w.uses.get i ++ w.owner)
  let leaf := (cut ++ (w.uses.get j ++ w.owner)) ++ [.body]
  let actual ← binderAt u.erase leaf
  if actual = owner then return [(← markAt u leaf, ← markAt u actual)] else return []

def Window.wire (w : Window d s cut) (i : Bool) :=
  (Lineage.inserted (d.request.uses.get i) w.leaf,Lineage.inserted (d.request.uses.get i) d.object)

theorem cell_value (w : Window d s cut) (fired : step s cut = some u) (i j : Bool) :
    w.cell u i j = some (if i = j then [w.wire i] else []) := by
  have owns : CopiedSourceBinder.Owns w.arg.erase w.owner [] :=
    ⟨.var 0,by rw [CompiledIdentityWindows.erased_subtree,w.identity]; rfl,rfl⟩
  have a := found_use (row w j)
  have b := found_use (row w i)
  have marks := CopiedSourceBinder.event (inside := []) fired w.redex owns a.2 a.2 a.1 a.1
    (show markAt w.arg (w.owner ++ [.body]) = some w.leaf from under w.identity [.body])
    (show markAt w.arg w.owner = some d.object by simpa using under w.identity [])
  have bound := marks.1.mpr rfl
  have equiv : cut ++ (w.uses.get j ++ w.owner) = cut ++ (w.uses.get i ++ w.owner) ↔ i = j := by
    simp only [List.append_cancel_left_eq,List.append_cancel_right_eq,arm_eq]
    exact eq_comm
  simp only [List.append_assoc] at marks bound
  by_cases same : i = j
  · subst j
    simp [Window.cell,Window.wire,List.append_assoc,bound,marks.2.1,marks.2.2]
  · have different := mt equiv.mp same
    simp [Window.cell,List.append_assoc,bound,different,same]

theorem select (w : Window d s cut) (fired : step s cut = some u) :
    BindingChoice.select (w.cell u) = some true := by
  apply BindingChoice.select_by_occupancy
  · intro i j
    rw [cell_value w fired]
    rfl
  · intro i j
    rw [BindingChoice.binding,cell_value w fired,Patch.supports_ann]
    cases i <;> cases j <;> simp

/-- Evaluate a complete four-cell table from one ordinary source contraction. -/
def inspect (d : Description) (s : Marked) (cut : Addr) : Option Bool := do
  let w ← expose d s cut
  let u ← step s cut
  BindingChoice.select (w.cell u)

theorem inspect_iff : inspect d s cut = some bit ↔
    (∃ w, expose d s cut = some w) ∧ bit = true := by
  constructor
  · intro hit
    obtain ⟨w,showed,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨u,fire,sel⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨⟨w,showed⟩,Option.some.inj (sel.symm.trans (select w fire))⟩
  · rintro ⟨⟨w,ex⟩,rfl⟩
    obtain ⟨u,fire⟩ := CompiledForkBeta.step_here w.redex
    simp [inspect,ex,fire,select w fire]

theorem expose_nonempty (w : Window d s cut) : (expose d s cut).isSome = true := by
  unfold expose
  split
  rotate_left
  · rename_i bad
    exact (bad _ _ _ _ w.redex).elim
  rename_i am m body arg here
  obtain ⟨rfl,h,rfl⟩ := Marked.app.inj (Option.some.inj (here.symm.trans w.redex))
  obtain ⟨rfl,rfl⟩ := Marked.lam.inj h
  simp only [dite_true]
  apply List.findSome?_isSome_iff.mpr
  have root : markAt w.arg w.owner = some d.object := by simpa using under w.identity []
  refine ⟨w.owner,SourceMarkWords.address_mem root,?_⟩
  split
  next target v obj =>
    obtain ⟨rfl,bodyEq⟩ := Marked.lam.inj (Option.some.inj (obj.symm.trans w.identity))
    obtain ⟨rfl,_⟩ := Marked.var.inj bodyEq
    simp only [dite_true]
    split
    next l r selL selR =>
      obtain rfl := Option.some.inj (selL.symm.trans w.left)
      obtain rfl := Option.some.inj (selR.symm.trans w.right)
      simp [w.apart]
    next bad => exact (bad _ _ w.left w.right).elim
  next bad => exact (bad _ _ w.identity).elim

def probe (d : Description) (s : Marked) := (addresses s).findSome? (inspect d s)

theorem probe_iff : probe d s = some bit ↔ (∃ cut, Nonempty (Window d s cut)) ∧ bit = true := by
  constructor
  · intro h
    obtain ⟨cut,_,hit⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨⟨w,_⟩,eq⟩ := inspect_iff.mp hit
    exact ⟨⟨cut,⟨w⟩⟩,eq⟩
  · rintro ⟨⟨cut,⟨w⟩⟩,rfl⟩
    have atCut := inspect_iff.mpr ⟨Option.isSome_iff_exists.mp (expose_nonempty w),rfl⟩
    have mem := SourceMarkWords.address_mem (m := w.appMark)
      (show markAt s cut = some w.appMark by simpa using under w.redex [])
    obtain ⟨bit,found⟩ := Option.isSome_iff_exists.mp
      ((List.findSome?_isSome_iff).mpr ⟨cut,mem,by simp [atCut]⟩ : (probe d s).isSome = true)
    obtain ⟨_,_,h⟩ := List.exists_of_findSome?_eq_some found
    exact (inspect_iff.mp h).2 ▸ found

def query (r : RefState) (p n : Nat) (moves : List Addr) : Option Bool := do
  let d ← locate r p n
  let t ← r.source?
  let s ← run (initial t) moves
  probe d s

theorem query_iff (src : r.source? = some t) : query r p n moves = some bit ↔
    (∃ d s cut, locate r p n = some d ∧ run (initial t) moves = some s ∧ Nonempty (Window d s cut)) ∧
    bit = true := by
  constructor
  · intro h
    obtain ⟨d,found,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',atSrc,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases src.symm.trans atSrc
    obtain ⟨s,legal,seen⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨cut,w⟩,yes⟩ := probe_iff.mp seen
    exact ⟨⟨d,s,cut,found,legal,w⟩,yes⟩
  · rintro ⟨⟨d,s,cut,found,legal,w⟩,rfl⟩
    simpa [query,src,found,legal] using probe_iff.mpr ⟨⟨cut,w⟩,rfl⟩

theorem agreement (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : query r p n moves = some bit) : LiveFan r p n ∧ compareRequests r p n = bit := by
  obtain ⟨⟨d,_,_,found,_,_⟩,rfl⟩ := (query_iff (RefState.source_of_steps closed pre)).mp hit
  exact ⟨(locate_iff.mp found).1,physical_ann closed pre found⟩

/-- Fuel counts steps to the exposed beta pre-state. The probe fires that
    beta to read each binder in the marked successor, also at fuel zero. -/
def search (r : RefState) (p n fuel : Nat) : Option (List Addr) := do
  let d ← locate r p n
  let t ← r.source?
  FiniteSourceHistory.findScript (fun s => (probe d s).isSome) fuel (initial t)

def answer (r : RefState) (p n fuel : Nat) : Option Bool := do
  query r p n (← search r p n fuel)

theorem answer_iff : answer r p n fuel = some bit ↔
    ∃ moves : List Addr, moves.length ≤ fuel ∧ query r p n moves = some bit := by
  constructor
  · intro h
    obtain ⟨moves,found,hit⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,_,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨moves,(FiniteSourceHistory.findScript_sound ok).1,hit⟩
  · rintro ⟨moves,bound,hit⟩
    obtain ⟨d,loc,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨t,src,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨s,legal,seen⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := (probe_iff.mp seen).2
    obtain ⟨xs,found⟩ := Option.isSome_iff_exists.mp (FiniteSourceHistory.findScript_complete
      (test := fun s => (probe d s).isSome) bound legal (Option.isSome_iff_exists.mpr ⟨_,seen⟩))
    obtain ⟨_,v,path,ok⟩ := FiniteSourceHistory.findScript_sound found
    obtain ⟨b,atV⟩ := Option.isSome_iff_exists.mp ok
    obtain rfl := (probe_iff.mp atV).2
    simp [answer,search,query,loc,src,found,path,atV]

theorem distinct_binders (w : Window d s cut) : (w.wire false).2 ≠ (w.wire true).2 := by
  intro same
  have uses : d.request.uses.first = d.request.uses.second :=
    (CopiedSourceBinder.inserted_injective ..).mp same
  exact w.apart (Option.some.inj (w.left.symm.trans (uses ▸ w.right)))

/-- The successful bounded query has an actual source continuation, a single
    marked successor containing both binder copies, and all four ordered lists.
    The last step is the observed beta itself. -/
theorem readback (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : answer r p n fuel = some bit) :
    ∃ (moves : List Addr) (d : Description) (s : Marked) (cut : Addr) (w : Window d s cut) (u : Marked),
      moves.length ≤ fuel ∧ locate r p n = some d ∧ run (initial t) moves = some s ∧
      expose d s cut = some w ∧ step s cut = some u ∧ run (initial t) (moves ++ [cut]) = some u ∧
      (∀ i j, w.cell u i j = some (if i = j then [w.wire i] else [])) ∧
      (w.wire false).2 ≠ (w.wire true).2 ∧
      BindingChoice.select (w.cell u) = some bit ∧ compareRequests r p n = bit := by
  obtain ⟨moves,bound,checked⟩ := answer_iff.mp hit
  obtain ⟨⟨d,s,cut,loc,legal,⟨w⟩⟩,rfl⟩ := (query_iff (RefState.source_of_steps closed pre)).mp checked
  obtain ⟨w,showed⟩ := Option.isSome_iff_exists.mp (expose_nonempty w)
  obtain ⟨u,fire⟩ := CompiledForkBeta.step_here w.redex
  exact ⟨moves,d,s,cut,w,u,bound,loc,legal,showed,fire,(CompiledIdentityBinding.after_script legal).trans fire,
    cell_value w fire,distinct_binders w,select w fire,physical_ann closed pre loc⟩

theorem answer_agrees (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : answer r p n fuel = some bit) : LiveFan r p n ∧ compareRequests r p n = bit := by
  obtain ⟨_,_,seen⟩ := answer_iff.mp hit
  exact agreement closed pre seen

end S8S10.PortOrigin.GeneralIdentityBindings
