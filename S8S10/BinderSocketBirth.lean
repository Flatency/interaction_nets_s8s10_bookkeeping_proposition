import S8S10.BinderSocketExclusion

namespace S8S10.PortOrigin.BinderSocketBirth

open Development (Mark Marked)
open Source (Addr subtermAt)
open FiniteSourceHistory (initial run step)
open RepeatedSource (markAt)
open IntervalSocketResiduals (Socket Base base)
open FrozenSocketOrigins (Origin locate)
open VariablePortReference (owner)
open SourceMarkWords (address? code)
open ProducerBindingTransport (Key)
open FanJointWitness (Cells)

/-- The two auxiliaries on the positive side are *new* binders. Variables on
    the negative splitter can still name occurrences *before* substitution. -/
structure Pins where
  caller : Mark
  object : Mark
  uses : Branches (List Mark)
  vars : Branches (List Mark)
  restrictTo : Option (List Addr)

private def socket : Origin → Option (Socket × Option (List Addr))
  | .front (.node .lam h) 0 q => some (⟨q,h⟩,none)
  | .front (.splitter f) j q => do
      guard (j < 2)
      return (⟨q,f.owner⟩,some (f.uses.get (j == 1)))
  | _ => none

def decode (t : Term) (g : Net Tag) (k : Key) : Option Pins := do
  let (s,scope) ← socket (← locate g k.1)
  let b ← base s
  let .object (.splitter f) ← locate g k.2 | none
  let vs ← NativeBinderSocketRead.negative t (.object (.splitter f))
  return ⟨b.caller,b.object,⟨b.uses false,b.uses true⟩,vs,scope⟩

def Pins.rows (p : Pins) := p.uses.first ++ p.uses.second
def Pins.cols (p : Pins) := p.vars.first ++ p.vars.second
def Pins.accepts (p : Pins) (x : Mark) := p.restrictTo.all fun uses => uses.contains x.origin

/-- All checks are on the *input* to a single genuine source beta. -/
structure Window (p : Pins) (s : Marked) (cut : Addr) where
  app : Mark
  body : Marked
  arg : Marked
  redex : RepeatedLocalHistory.subtree s cut = some (.app app (.lam p.caller body) arg)
  binder : ∃ q inner, markAt arg q = some p.object ∧ subtermAt arg.erase q = some (.lam inner)
  rows : ∀ m ∈ p.rows, ∃ v, subtermAt body.erase v = some (.var (v.count .body)) ∧ markAt body v = some m
  cols : ∀ x ∈ p.cols, ∃ q k, markAt arg q = some x ∧ subtermAt arg.erase q = some (.var k) ∧ (owner s x).isSome

private def atNode (s : Marked) (x : Mark) := (FiniteSourceHistory.addresses s).filter fun q => markAt s q == some x

def inspect (p : Pins) (s : Marked) (cut : Addr) : Bool :=
  match RepeatedLocalHistory.subtree s cut with
  | some (.app _ (.lam c body) arg) => c == p.caller &&
    ((atNode arg p.object).any fun q => (subtermAt arg.erase q).any (fun | .lam _ => true | _ => false)) &&
    (p.rows.all fun m => (atNode body m).any fun v => subtermAt body.erase v == some (.var (v.count .body))) &&
    (p.cols.all fun x => (owner s x).isSome && (atNode arg x).any fun q =>
      (subtermAt arg.erase q).any (fun | .var _ => true | _ => false))
  | _ => false

/-- Order and multiplicities come from the four native arms. The queried
    owner is the lexical owner of the residual variable, computed in the
    successor. An empty cell is meaningful only after window validation. -/
def Pins.after (p : Pins) (f : Mark → Option Mark) : Cells := fun i j => some <|
  (p.uses.get i).flatMap fun m => (p.vars.get j).filterMap fun x =>
    let v := Lineage.inserted m x
    let b := Lineage.inserted m p.object
    if p.accepts x && f v == some b then some (v,b) else none

def Pins.before (p : Pins) (f : Mark → Option Mark) : Cells := fun i j => some <|
  (p.uses.get i).flatMap fun m => (p.vars.get j).filterMap fun x =>
    let v := Lineage.inserted m x
    let b := Lineage.inserted m p.object
    if p.accepts x && (f x).map (SourceCopyOwner.copiedOwner m) == some b then some (v,b) else none

def probe (p : Pins) (s : Marked) (cut : Addr) : Option Cells := do
  guard (inspect p s cut)
  let u ← step s cut
  return p.after (owner u)

private theorem mem_atNode : q ∈ atNode s x ↔ markAt s q = some x := by
  simp only [atNode,List.mem_filter,beq_iff_eq]
  exact ⟨And.right,fun h => ⟨SourceMarkWords.address_mem h,h⟩⟩

private theorem lamAt (t : Option Term) : t.any (fun | .lam _ => true | _ => false) = true ↔ ∃ b, t = some (.lam b) := by
  cases t with
  | none => simp
  | some a => cases a <;> simp

private theorem varAt (t : Option Term) : t.any (fun | .var _ => true | _ => false) = true ↔ ∃ k, t = some (.var k) := by
  cases t with
  | none => simp
  | some a => cases a <;> simp

theorem inspect_iff : inspect p s cut = true ↔ Nonempty (Window p s cut) := by
  cases h : RepeatedLocalHistory.subtree s cut with
  | none =>
    constructor
    · simp [inspect,h]
    · rintro ⟨w⟩; rw [w.redex] at h; cases h
  | some node =>
    cases node with
    | var | lam =>
      constructor
      · simp [inspect,h]
      · rintro ⟨w⟩; rw [w.redex] at h; cases h
    | app ap f a =>
      cases f with
      | var | app =>
        constructor
        · simp [inspect,h]
        · rintro ⟨w⟩; rw [w.redex] at h; cases h
      | lam c body =>
        simp only [inspect,h,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true,
          mem_atNode,lamAt,varAt]
        constructor
        · rintro ⟨⟨⟨rfl,⟨q,m,b,lb⟩⟩,rows⟩,cols⟩
          refine ⟨⟨ap,body,a,h,⟨q,b,m,lb⟩,fun m hm => ?_,fun x hx => ?_⟩⟩
          · obtain ⟨v,atM,use⟩ := rows m hm; exact ⟨v,use,atM⟩
          · obtain ⟨own,q,atX,k,leaf⟩ := cols x hx; exact ⟨q,k,atX,leaf,own⟩
        · rintro ⟨⟨a',body',arg',red,old,rows,cols⟩⟩
          cases Option.some.inj (h.symm.trans red)
          obtain ⟨q,b,m,lb⟩ := old
          refine ⟨⟨⟨rfl,q,m,b,lb⟩,fun x hx => ?_⟩,fun x hx => ?_⟩
          · obtain ⟨v,u,n⟩ := rows x hx; exact ⟨v,n,u⟩
          · obtain ⟨v,k,atV,leaf,own⟩ := cols x hx; exact ⟨own,v,atV,k,leaf⟩

/-- A row's new variable and binder are located independently at the output
    of the actual substitution. The computed owner also handles external binders. -/
theorem residual (start : run (initial t) ps = some s) (w : Window p s cut)
    (fire : step s cut = some u) (row : m ∈ p.rows) (col : x ∈ p.cols) :
    (∃ q, markAt u q = some (Lineage.inserted m p.object)) ∧
    (∃ v, markAt u v = some (Lineage.inserted m x)) ∧
    owner u (Lineage.inserted m x) = (owner s x).map (SourceCopyOwner.copiedOwner m) := by
  obtain ⟨v,use,atM⟩ := w.rows _ row
  obtain ⟨q,k,atX,_,bound⟩ := w.cols _ col
  obtain ⟨l,_,atB,_⟩ := w.binder
  obtain ⟨b,old⟩ := Option.isSome_iff_exists.mp bound
  have born := RepeatedLocalHistory.subtree_after_step fire
  simp only [RepeatedLocalHistory.contractumAt,w.redex] at born
  have addr (a : Addr) (node : Mark) (atN : markAt w.arg a = some node) :
      markAt u (cut ++ (v ++ a)) = some (Lineage.inserted m node) := by
    rw [DynamicBinderPorts.under (b := Development.inst w.body w.arg) born,
      Development.mark_after_inst _ _ _ _ m use atM,atN]
    rfl
  exact ⟨⟨_,addr l _ atB⟩,⟨_,addr q _ atX⟩,by
    rw [old]; exact SourceCopyOwner.at_beta start fire w.redex use atM atX old⟩

private theorem flatEq {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,h x (.head _),ih (fun y hy => h y (.tail _ hy))]

private theorem filterEq {l : List α} {f g : α → Option β} (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.filterMap_cons,h x (.head _),ih (fun y hy => h y (.tail _ hy))]

private theorem arm_mem (a : Branches (List Mark)) (h : x ∈ a.get i) : x ∈ a.first ++ a.second := by
  cases i <;> simp_all [Branches.get]

theorem table_eq (start : run (initial t) ps = some s) (w : Window p s cut)
    (fire : step s cut = some u) : p.after (owner u) = p.before (owner s) := by
  funext i j
  apply congrArg some
  apply flatEq
  intro m hm
  apply filterEq
  intro x hx
  simp only [(residual start w fire (arm_mem _ hm) (arm_mem _ hx)).2.2]

def reports : SourceReportSchedules.Reports := fun t g k xs out =>
  ∃ p pre cut s u, decode t g k = some p ∧ xs = pre ++ [cut] ∧ run (initial t) pre = some s ∧
    Nonempty (Window p s cut) ∧ step s cut = some u ∧ out = p.after (owner u)

theorem witness (dec : decode t g k = some p) (start : run (initial t) pre = some s)
    (h : probe p s cut = some out) : reports t g k (pre ++ [cut]) out := by
  unfold probe at h
  by_cases ok : inspect p s cut = true
  · obtain ⟨u,fire,eq⟩ := Option.bind_eq_some_iff.mp
      (by simpa [ok,guard] using h : ((step s cut).bind fun u => some (p.after (owner u))) = some out)
    exact ⟨_,_,_,_,_,dec,rfl,start,inspect_iff.mp ok,fire,(Option.some.inj eq).symm⟩
  · simp [ok,guard,failure,Option.bind] at h

theorem determined (ct : t.Closed) (dec : decode t g k = some p)
    (agree : ∀ x ∈ p.cols, ∀ b ∈ OrderedCopyHistories.candidates t x, model x = some b)
    (read : reports t g k xs out) : out = p.before model := by
  obtain ⟨q,_,_,s,_,hit,_,start,⟨w⟩,fire,rfl⟩ := read
  cases Option.some.inj (hit.symm.trans dec)
  rw [table_eq start w fire]
  funext i j
  apply congrArg some
  apply flatEq
  intro m _
  apply filterEq
  intro x hx
  have member := arm_mem _ hx
  obtain ⟨_,_,_,_,bound⟩ := w.cols x member
  obtain ⟨b,edge⟩ := Option.isSome_iff_exists.mp bound
  simp only [edge,BinderSocketExclusion.owner_agrees ct (FiniteSourceHistory.reach_of_run start)
    (agree _ member) edge]

def Pins.ordered (p : Pins) := p.rows.all fun m =>
  p.cols.all fun x => MarkedScopeOrder.before (MarkedScopeOrder.path m) (MarkedScopeOrder.path x)

theorem ordered (start : run (initial t) pre = some s) (w : Window p s cut) : p.ordered = true := by
  apply List.all_eq_true.mpr
  intro m row
  apply List.all_eq_true.mpr
  intro x col
  obtain ⟨v,_,atM⟩ := w.rows _ row
  obtain ⟨q,_,atX,_,_⟩ := w.cols _ col
  exact MarkedScopeOrder.across_application (p := .body :: v)
    (MarkedScopeOrder.ordered_subtree (MarkedScopeOrder.reachable (FiniteSourceHistory.reach_of_run start)) w.redex) atM atX

theorem required_order (dec : decode t g k = some p) (h : reports t g k xs w) : p.ordered = true := by
  obtain ⟨_,_,_,_,_,hit,_,start,⟨win⟩,_⟩ := h
  cases Option.some.inj (hit.symm.trans dec)
  exact ordered start win

def Pins.native (p : Pins) : NativeBinderSocketRead.Arms :=
  ⟨⟨p.uses.first.map (Lineage.inserted · p.object),p.uses.second.map (Lineage.inserted · p.object)⟩,p.vars,p.restrictTo⟩

private theorem positive (hit : socket o = some (s,sc)) :
    NativeBinderSocketRead.positive o = some (⟨s.arm false,s.arm true⟩,sc) := by
  cases o with
  | object => cases hit
  | front obj j q => cases obj with
    | node tag h => cases tag <;> cases j <;> cases hit <;> rfl
    | splitter f =>
      by_cases small : j < 2
      · have eq : ((⟨q,f.owner⟩ : Socket),some (f.uses.get (j == 1))) = (s,sc) := by
          simpa [socket,small,guard] using hit
        cases eq
        simp [NativeBinderSocketRead.positive,small,guard]
        rfl
      · simp [socket,small,guard,failure,Option.bind] at hit

/-- Both readers retrieve exactly the same physical auxiliaries, including
    the splitter's restriction and its order of branches. -/
theorem native (dec : decode t g k = some p) : NativeBinderSocketRead.decode t g k = some p.native := by
  obtain ⟨pos,l,dec⟩ := Option.bind_eq_some_iff.mp dec
  obtain ⟨⟨s,sc⟩,atS,dec⟩ := Option.bind_eq_some_iff.mp dec
  obtain ⟨b,atB,dec⟩ := Option.bind_eq_some_iff.mp dec
  obtain ⟨neg,r,rest⟩ := Option.bind_eq_some_iff.mp dec
  cases neg with
  | front => cases rest
  | object obj => cases obj with
    | node => cases rest
    | splitter f =>
      obtain ⟨vs,n,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj eq
      simp [NativeBinderSocketRead.decode,l,r,Option.bind,positive atS,n,Pins.native,IntervalSocketResiduals.arm_eq b]

/-- For a closed source, obtain the old bindings from the actual Lamping
    input graph and finite copy histories. The successor is never queried
    by this reader. Its four lists coincide with the successor observations. -/
def computed : SourceReportSchedules.Reports := fun t g k xs out =>
  ∃ (ct : t.Closed) (p : Pins) (pre : List Addr) (cut : Addr) (st : VariableHistorySearch.State),
    decode t g k = some p ∧ xs = pre ++ [cut] ∧ VariableHistorySearch.Valid t pre st ∧
    Nonempty (Window p st.term cut) ∧ out = p.before (VariableHistorySeed.answer (InputGraphBindingLookup.input t ct) st)

theorem computed_iff (ct : t.Closed) : computed t g k xs out ↔ reports t g k xs out := by
  constructor
  · rintro ⟨_,p,pre,cut,st,hit,rfl,ok,⟨w⟩,rfl⟩
    obtain ⟨u,fire⟩ := CompiledForkBeta.step_here w.redex
    refine ⟨p,pre,cut,st.term,u,hit,rfl,ok.ran,⟨w⟩,fire,?_⟩
    rw [table_eq ok.ran w fire,show VariableHistorySeed.answer (InputGraphBindingLookup.input t ct) st = owner st.term
      from funext (InputGraphBindingLookup.dynamic ct ok)]
  · rintro ⟨p,pre,cut,s,u,hit,rfl,ran,⟨w⟩,fire,rfl⟩
    obtain ⟨st,_,eq,ok⟩ := VariableHistorySearch.replay ran
    subst s
    refine ⟨ct,p,pre,cut,st,hit,rfl,ok,⟨w⟩,?_⟩
    rw [table_eq ran w fire,show VariableHistorySeed.answer (InputGraphBindingLookup.input t ct) st = owner st.term
      from funext (InputGraphBindingLookup.dynamic ct ok)]

abbrev combined := DescendantWindowSpec.add NativeBinderSocketRead.computed computed
abbrev source := DescendantWindowSpec.add NativeBinderSocketRead.source reports

theorem combined_iff (ct : t.Closed) : combined t g k xs w ↔ source t g k xs w :=
  or_congr (NativeBinderSocketRead.reports_iff ct) (computed_iff ct)

end S8S10.PortOrigin.BinderSocketBirth
