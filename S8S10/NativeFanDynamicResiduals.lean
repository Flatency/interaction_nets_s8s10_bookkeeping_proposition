import S8S10.NativeFanSemanticCorrespondence
import Lamping.Lamping.ProperNodeAncestry

namespace S8S10.PortOrigin.NativeFanDynamicResiduals

open Lamping AG Graph

/-- A retained node or the actual occurrence of a copy in an AG right-hand net.
At fan/fan interaction the two copies of each parent have distinct addresses. -/
inductive Birth where
  | kept
  | fanPassive (branch : Bool)
  | fanActive (aux : Bool)
  | croPassive
  | braPassive
  | croActive (aux : Bool)
  | braActive (aux : Bool)
  deriving DecidableEq, Repr

def Birth.level (b : Birth) (i : Nat) : Nat :=
  match b with
  | .croPassive => i-1
  | .braPassive => i+1
  | _ => i

def Birth.label (b : Birth) (x : Graph.Label AG.signature) : Graph.Label AG.signature :=
  ⟨x.sort,b.level x.index⟩

private def number : (f : Op) → Aux f → Bool
  | .app, a | .lam, a | .fan, a => a
  | .cro, _ | .bra, _ => false

private theorem number_injective (f : Op) : Function.Injective (number f) := by
  cases f <;> intro x y eq <;> first | exact eq | cases x; cases y; rfl

private def sample : (f : Op) → Aux f
  | .app | .lam | .fan => false
  | .bra | .cro => ()

private def rhsOrigin : (s : Schema) → s.right.N → (Unit ⊕ Unit) × Birth
  | .beta _, x | .fanCancel _,x | .croCancel _,x | .braCancel _,x => nomatch x
  | .fanAction _ _ _ _, .inl branch => (.inr (),.fanPassive branch)
  | .fanAction f _ _ _, .inr a => (.inl (),.fanActive (number f a))
  | .croAction _ _ _ _, .inl () => (.inr (),.croPassive)
  | .croAction f _ _ _, .inr a => (.inl (),.croActive (number f a))
  | .braAction _ _ _ _, .inl () => (.inr (),.braPassive)
  | .braAction f _ _ _, .inr a => (.inl (),.braActive (number f a))

private def canonical {K : Type} (s : Schema) : K ⊕ s.right.N → (K ⊕ (Unit ⊕ Unit)) × Birth
  | .inl k => (.inl k,.kept)
  | .inr v => let p := rhsOrigin s v; (.inr p.1,p.2)

private theorem rhs_injective (s : Schema) : Function.Injective (rhsOrigin s) := by
  cases s with
  | beta | fanCancel | croCancel | braCancel => intro x; exact nomatch x
  | fanAction f _ _ _ | croAction f _ _ _ | braAction f _ _ _ =>
    rintro (x | x) (y | y) eq <;> simp [rhsOrigin] at eq ⊢ <;>
      first | exact congrArg Sum.inl eq | exact congrArg Sum.inr (number_injective f eq) | rfl

private theorem canonical_injective {K : Type} (s : Schema) : Function.Injective (canonical (K := K) s) := by
  rintro (k | x) (j | y) eq <;> simp [canonical] at eq ⊢
  · exact eq
  · exact rhs_injective s (Prod.ext eq.1 eq.2)

private theorem canonical_label {K B W V : Type} [FiniteNames K] [FiniteNames B] [FiniteNames W] [FiniteNames V]
    {s : Schema} {fixed : K → Graph.Label AG.signature} (site : PathSite s fixed (B := B) (W := W) (V := V))
    (v : K ⊕ s.right.N) : site.reduce.label v = (canonical s v).2.label (site.net.label (canonical s v).1) := by
  cases v with
  | inl n => rfl
  | inr v =>
    cases s with
    | beta | fanCancel | croCancel | braCancel => exact nomatch v
    | fanAction | croAction | braAction => cases v with | inl a => cases a <;> rfl | inr a => rfl

section

variable {B : Type} [FiniteNames B]
variable {g h z a : ActualNet B} {s : Schema} {ss ts : List Schema}

/-- Retain the actual decomposition used by a graph rewrite. Different
isomorphic presentations of a graph can have different node names. -/
inductive SiteMap (s : Schema) (g h : ActualNet B) : Type 1 where
  | atSite {K W V : Type} [FiniteNames K] [FiniteNames W] [FiniteNames V]
      (fixed : K → Graph.Label AG.signature) (site : PathSite s fixed (B := B) (W := W) (V := V))
      (before : NetIso g.net site.net) (after : NetIso site.reduce h.net)

def SiteMap.graphStep (p : SiteMap s g h) : GraphStep s g h := by
  cases p with | atSite _ site a b => exact .atSite _ site a b

theorem registeredStep (step : GraphStep s g h) : Nonempty (SiteMap s g h) := by
  cases step with | atSite _ site a b => exact ⟨.atSite _ site a b⟩

def SiteMap.back (p : SiteMap s g h) (z : h.Node) : g.Node × Birth := by
  cases p with
  | atSite fixed site before after =>
    let c := canonical s (after.nodes.invFun z)
    exact (before.nodes.invFun c.1,c.2)

theorem SiteMap.label_back (p : SiteMap s g h) (z : h.Node) :
    h.net.label z = (p.back z).2.label (g.net.label (p.back z).1) := by
  cases p with
  | atSite k site before after =>
    let cur := after.nodes.invFun z
    let old := (canonical s cur).1
    have past := before.labels (before.nodes.invFun old)
    rw [before.nodes.right_inv] at past
    have final := after.labels cur
    rw [show after.nodes cur = z from after.nodes.right_inv z] at final
    exact final.trans ((canonical_label site cur).trans (congrArg (canonical s cur).2.label past))

theorem SiteMap.back_injective (p : SiteMap s g h) : Function.Injective p.back := by
  cases p with
  | atSite k site before after =>
    intro x y eq
    have src := congrArg before.nodes (congrArg Prod.fst eq)
    simp only [SiteMap.back,before.nodes.right_inv] at src
    have snd := congrArg Prod.snd eq
    have same : after.nodes.invFun x = after.nodes.invFun y := canonical_injective s
      (Prod.ext src snd)
    simpa only [after.nodes.right_inv] using congrArg after.nodes same

private def lost {K : Type} : (s : Schema) → (K ⊕ (Unit ⊕ Unit)) → Prop
  | .fanCancel _, .inr _ => True
  | _,_ => False

def SiteMap.cancels (p : SiteMap s g h) (x : g.Node) : Prop := by
  cases p with | atSite fixed site before after => exact lost s (before.nodes x)

private theorem canonical_progress {K B W V : Type} [FiniteNames K] [FiniteNames B] [FiniteNames W] [FiniteNames V]
    {s : Schema} {fixed : K → Graph.Label AG.signature} (site : PathSite s fixed (B := B) (W := W) (V := V))
    (x : K ⊕ (Unit ⊕ Unit)) (fan : (site.net.label x).sort = .op .fan) :
    lost s x ∨ ∃ v : K ⊕ s.right.N, (canonical s v).1 = x := by
  cases x with
  | inl k => exact .inr ⟨.inl k,rfl⟩
  | inr side =>
    cases side with
    | inl u =>
      cases u
      cases s with
      | beta | croCancel | braCancel | croAction | braAction => cases fan
      | fanCancel => exact .inl trivial
      | fanAction f _ _ _ => exact .inr ⟨.inr (.inr (sample f)),rfl⟩
    | inr u =>
      cases u
      cases s with
      | beta | croCancel | braCancel => cases fan
      | fanCancel => exact .inl trivial
      | fanAction => exact .inr ⟨.inr (.inl false),rfl⟩
      | croAction | braAction => exact .inr ⟨.inr (.inl ()),rfl⟩

theorem SiteMap.progress (p : SiteMap s g h) (x : g.Node) (fan : (g.net.label x).sort = .op .fan) :
    p.cancels x ∨ ∃ z, (p.back z).1 = x := by
  cases p with
  | atSite k site before after =>
    have kind : (site.net.label (before.nodes x)).sort = .op .fan := by rw [before.labels]; exact fan
    rcases canonical_progress site (before.nodes x) kind with gone | ⟨v,hv⟩
    · exact .inl gone
    · refine .inr ⟨after.nodes v,?_⟩
      simp only [SiteMap.back,after.nodes.left_inv,hv,before.nodes.left_inv]

theorem SiteMap.no_child (p : SiteMap s g h) {x : g.Node} (gone : p.cancels x) (v : h.Node) : (p.back v).1 ≠ x := by
  cases p with
  | atSite k site before after =>
    intro eq
    have same := congrArg before.nodes eq
    simp only [SiteMap.back,before.nodes.right_inv] at same
    change lost s (before.nodes x) at gone
    rw [← same] at gone
    generalize after.nodes.invFun v = c at gone
    cases c with
    | inl k => cases s <;> cases gone
    | inr z =>
      cases s with
      | beta | fanCancel | croCancel | braCancel => exact nomatch z
      | fanAction | croAction | braAction => cases gone

theorem SiteMap.cancel_schema (p : SiteMap s g h) {x} (gone : p.cancels x) : ∃ i, s = .fanCancel i := by
  cases p with
  | atSite _ site before _ =>
    change lost s (before.nodes x) at gone
    cases s <;> first | exact ⟨_,rfl⟩ | contradiction

/-- The ordered active and passive vertices on the source side of this
actual principal component, in the node carrier before its site isomorphism. -/
def SiteMap.ends (p : SiteMap s g h) : g.Node × g.Node := by
  cases p with | atSite k site before after => exact (before.nodes.invFun (.inr (.inl ())),before.nodes.invFun (.inr (.inr ())))

theorem SiteMap.end_labels (p : SiteMap s g h) :
    g.net.label p.ends.1 = AG.label s.active s.low ∧ g.net.label p.ends.2 = AG.label s.passive s.high := by
  cases p with
  | atSite k site before after =>
    constructor <;> rw [← before.labels] <;> simp only [SiteMap.ends,before.nodes.right_inv] <;> rfl

theorem SiteMap.ends_ne (p : SiteMap s g h) : p.ends.1 ≠ p.ends.2 := by
  cases p with
  | atSite k site before after =>
    intro eq
    have impossible := congrArg before.nodes eq
    simp only [SiteMap.ends,before.nodes.right_inv] at impossible
    exact nomatch Sum.inr.inj impossible

theorem SiteMap.cancels_end (p : SiteMap s g h) {x : g.Node} (gone : p.cancels x) :
    x = p.ends.1 ∨ x = p.ends.2 := by
  obtain ⟨i,rfl⟩ := p.cancel_schema gone
  cases p with
  | atSite k site before after =>
    change lost (.fanCancel i) (before.nodes x) at gone
    cases he : before.nodes x with
    | inl old => rw [he] at gone; contradiction
    | inr side =>
      have eq := (before.nodes.left_inv x).symm.trans (congrArg before.nodes.invFun he)
      cases side with
      | inl u => cases u; exact .inl eq
      | inr u => cases u; exact .inr eq

/-- A carrier map for each physical step and the boundary-fixing final
isomorphism. The ordinary trace provides this data for arbitrary schemas. -/
inductive Route : (g h : ActualNet B) → List Schema → Type 1 where
  | iso {g h} (same : NetIso g.net h.net) : Route g h []
  | cons {g h z s ss} (head : SiteMap s g h) (tail : Route h z ss) : Route g z (s :: ss)

theorem registered {g h : ActualNet B} (trace : GraphTrace g h ss) : Nonempty (Route g h ss) := by
  induction trace with
  | iso same => exact ⟨.iso same⟩
  | cons step _ ih =>
    obtain ⟨p⟩ := registeredStep step
    obtain ⟨q⟩ := ih
    exact ⟨.cons p q⟩

def Route.graphTrace (r : Route g h ss) : GraphTrace g h ss := by
  induction r with
  | iso same => exact .iso same
  | cons head _ ih => exact .cons head.graphStep ih

def Route.back {g h : ActualNet B} {ss} (r : Route g h ss) (v : h.Node) : g.Node × List Birth :=
  match r with
  | .iso same => (same.nodes.invFun v,[])
  | .cons head tail =>
    let (mid,word) := tail.back v
    let (old,kind) := head.back mid
    (old,kind :: word)

theorem Route.label_back (r : Route g h ss) (v : h.Node) :
    h.net.label v = (r.back v).2.foldl (fun l b => b.label l) (g.net.label (r.back v).1) := by
  induction r with
  | iso same =>
    have eq := same.labels (same.nodes.invFun v)
    simpa only [same.nodes.right_inv] using eq
  | cons head tail ih =>
    simpa only [Route.back,List.foldl_cons,← head.label_back] using ih v

theorem Route.back_injective (r : Route g h ss) : Function.Injective r.back := by
  induction r with
  | iso same =>
    intro x y eq
    have same' := congrArg same.nodes (congrArg Prod.fst eq)
    simpa only [Route.back,same.nodes.right_inv] using same'
  | cons head tail ih =>
    intro x y eq
    have rootEq := congrArg Prod.fst eq
    have parts : (head.back (tail.back x).1).2 = (head.back (tail.back y).1).2 ∧
        (tail.back x).2 = (tail.back y).2 := List.cons.inj (congrArg Prod.snd eq)
    have middle := head.back_injective (Prod.ext rootEq parts.1)
    exact ih (Prod.ext middle parts.2)

/-- All branches of this particular source node die at actual fan
cancellations. After a copy the condition follows every surviving child. -/
def Route.extinct {g h : ActualNet B} {ss} (r : Route g h ss) (x : g.Node) : Prop :=
  match r with
  | .iso _ => False
  | .cons head tail => head.cancels x ∨
    (∃ mid, (head.back mid).1 = x) ∧ ∀ mid, (head.back mid).1 = x → tail.extinct mid

theorem Route.extinct_iff (r : Route g h ss) (x : g.Node) (fan : (g.net.label x).sort = .op .fan) :
    r.extinct x ↔ ¬ ∃ z, (r.back z).1 = x := by
  induction r with
  | iso same =>
    refine ⟨False.elim,fun none => none ⟨same.nodes x,same.nodes.left_inv x⟩⟩
  | @cons g m h s ss step tail ih =>
    have kind {v : m.Node} (parent : (step.back v).1 = x) : (m.net.label v).sort = .op .fan := by
      rw [step.label_back,parent]
      exact fan
    constructor
    · rintro (killed | ⟨_,all⟩) ⟨z,hit⟩
      · exact step.no_child killed (tail.back z).1 hit
      · exact (ih _ (kind hit)).mp (all _ hit) ⟨z,rfl⟩
    · intro no
      rcases step.progress x fan with killed | child
      · exact .inl killed
      · refine .inr ⟨child,fun mid parent => (ih mid (kind parent)).mpr ?_⟩
        rintro ⟨z,hz⟩
        exact no ⟨z,(congrArg (fun y => (step.back y).1) hz).trans parent⟩

theorem Route.cancel_mem (r : Route g h ss) {x : g.Node} (dead : r.extinct x) : ∃ i, Schema.fanCancel i ∈ ss := by
  induction r with
  | iso => contradiction
  | cons head tail ih =>
    rcases dead with killed | ⟨⟨mid,parent⟩,later⟩
    · obtain ⟨i,eq⟩ := head.cancel_schema killed
      exact ⟨i,eq ▸ .head _⟩
    · obtain ⟨i,mem⟩ := ih (later mid parent)
      exact ⟨i,.tail _ mem⟩

private def SiteMap.preIso (p : SiteMap s g h) (iso : NetIso a.net g.net) : SiteMap s a h := by
  cases p with | atSite k site i j => exact .atSite k site (iso.trans i) j

private def Route.preIso (p : Route g h ss) (iso : NetIso a.net g.net) : Route a h ss :=
  match p with
  | .iso j => .iso (iso.trans j)
  | .cons head tail => .cons (head.preIso iso) tail

private theorem Route.preIso_back (p : Route g h ss) (iso : NetIso a.net g.net) (v : h.Node) :
    ((p.preIso iso).back v) = (iso.nodes.invFun (p.back v).1,(p.back v).2) := by
  cases p with
  | iso j => rfl
  | cons head tail => cases head; rfl

def Route.append {g h z : ActualNet B} {ss ts} (p : Route g h ss) (q : Route h z ts) : Route g z (ss ++ ts) :=
  match p with
  | .iso same => q.preIso same
  | .cons head tail => .cons head (tail.append q)

/-- Restart the same physical transport at any checkpoint, preserving the
exact intermediate node and both chronological strings of copy choices. -/
theorem Route.back_append (p : Route g h ss) (q : Route h z ts) (v : z.Node) :
    (p.append q).back v = ((p.back (q.back v).1).1,(p.back (q.back v).1).2 ++ (q.back v).2) := by
  induction p with
  | iso iso => exact q.preIso_back iso v
  | cons head tail ih =>
    change ((head.back ((tail.append q).back v).1).1,(head.back ((tail.append q).back v).1).2 :: ((tail.append q).back v).2) = _
    rw [ih q]
    rfl

/-- Enumerate all present descendants of one earlier physical occurrence,
retaining the O/star or bracket step used by each of its copies. -/
def Route.fiber {g h : ActualNet B} {ss} (r : Route g h ss) [DecidableEq g.Node] (x : g.Node) :
    List (h.Node × List Birth) :=
  (FiniteNames.all : List h.Node).filterMap fun z =>
    let a := r.back z
    if a.1 = x then some (z,a.2) else none

theorem Route.mem_fiber (r : Route g h ss) [DecidableEq g.Node] {x : g.Node} {z : h.Node} {word} :
    (z,word) ∈ r.fiber x ↔ r.back z = (x,word) := by
  constructor
  · intro mem
    obtain ⟨u,_,hit⟩ := List.mem_filterMap.mp mem
    dsimp only at hit
    split at hit <;> try contradiction
    cases hit
    exact Prod.ext (by assumption) rfl
  · intro hit
    apply List.mem_filterMap.mpr
    exact ⟨z,FiniteNames.complete _,by simp [hit]⟩

theorem Route.empty_iff (r : Route g h ss) [DecidableEq g.Node] (x : g.Node) (fan : (g.net.label x).sort = .op .fan) :
    r.fiber x = [] ↔ r.extinct x := by
  rw [r.extinct_iff x fan]
  constructor
  · rintro empty ⟨z,old⟩
    have mem := r.mem_fiber.mpr (show r.back z = (x,(r.back z).2) from Prod.ext old rfl)
    simp [empty] at mem
  · intro no
    apply Classical.byContradiction
    intro ne
    obtain ⟨⟨z,w⟩,mem⟩ := List.exists_mem_of_ne_nil _ ne
    exact no ⟨z,congrArg Prod.fst (r.mem_fiber.mp mem)⟩

def levels (w : List Birth) (i : Nat) := w.foldl (fun j b => b.level j) i

private theorem fold_label (w : List Birth) (x : Graph.Label AG.signature) :
    w.foldl (fun l b => b.label l) x = ⟨x.sort,levels w x.index⟩ := by
  induction w generalizing x with
  | nil => rfl
  | cons b bs ih => exact ih (b.label x)

theorem Route.fan_label (r : Route g h ss) [DecidableEq g.Node] {x : g.Node} {z w}
    (old : g.net.label x = AG.label .fan i) (member : (z,w) ∈ r.fiber x) :
    h.net.label z = AG.label .fan (levels w i) := by
  rw [r.label_back,r.mem_fiber.mp member]
  simp only [old,fold_label]
  rfl

theorem Route.word_unique (r : Route g h ss) [DecidableEq g.Node] {x : g.Node} {v z w}
    (a : (v,w) ∈ r.fiber x) (b : (z,w) ∈ r.fiber x) : v = z :=
  r.back_injective ((r.mem_fiber.mp a).trans (r.mem_fiber.mp b).symm)

theorem Route.fiber_append (p : Route g h ss) (q : Route h z ts) [DecidableEq g.Node] [DecidableEq h.Node]
    {x : g.Node} {v : z.Node} {w} : (v,w) ∈ (p.append q).fiber x ↔
      ∃ y a b, (y,a) ∈ p.fiber x ∧ (v,b) ∈ q.fiber y ∧ w = a ++ b := by
  simp only [Route.mem_fiber,Route.back_append]
  constructor
  · intro hit
    have old := congrArg Prod.fst hit
    have word := congrArg Prod.snd hit
    refine ⟨(q.back v).1,(p.back (q.back v).1).2,(q.back v).2,?_,rfl,word.symm⟩
    exact Prod.ext (show (p.back (q.back v).1).1 = x from old) rfl
  · rintro ⟨y,a,b,hy,hv,rfl⟩
    simp only [hv,hy]

omit [FiniteNames B] in
private theorem canonical_proper {K W V : Type} [FiniteNames K] [FiniteNames W] [FiniteNames V]
    {k : K → Graph.Label AG.signature} {site : PathSite s k (B := B) (W := W) (V := V)}
    {old cur} (parent : SiteNodeParent site old cur) : (canonical s cur).1 = old := by
  cases parent with
  | kept => rfl
  | copied _ copy => cases copy <;> rfl

/-- On proper nodes this same carrier map gives Flatency's physical parent
with the actual source and target isomorphisms of this rewrite. -/
theorem SiteMap.proper_parent (p : SiteMap s g h) (cur : h.Node) (proper : op = .app ∨ op = .lam)
    (kind : (h.net.label cur).sort = .op op) : PhysicalNodeParent s g h (p.back cur).1 cur := by
  cases p with
  | atSite k site before after =>
    let v := after.nodes.invFun cur
    have now : after.nodes v = cur := after.nodes.right_inv _
    have knd : (site.reduce.label v).sort = .op op := by rw [← after.labels v,now]; exact kind
    obtain ⟨old,parent,_⟩ := site.proper_node_parent v proper knd
    refine .atSite k site before after _ _ old v ?_ now parent
    exact (before.nodes.right_inv _).trans (canonical_proper parent)

theorem Route.sort_back (r : Route g h ss) (v : h.Node) :
    (h.net.label v).sort = (g.net.label (r.back v).1).sort := by
  rw [r.label_back,fold_label]

theorem Route.index_back (r : Route g h ss) (v : h.Node) :
    (h.net.label v).index = levels (r.back v).2 (g.net.label (r.back v).1).index := by
  rw [r.label_back,fold_label]

theorem Route.proper_ancestry (r : Route g h ss) (cur : h.Node) (proper : op = .app ∨ op = .lam)
    (kind : (h.net.label cur).sort = .op op) : ProperNodeAncestry g h ss (r.back cur).1 cur := by
  induction r with
  | iso same =>
    have w := ProperNodeAncestry.iso same (same.nodes.invFun cur)
    simpa only [same.nodes.right_inv] using w
  | cons head tail ih =>
    exact .cons (head.proper_parent _ proper ((tail.sort_back cur).symm.trans kind)) (ih cur kind)

end

open Compiler.CompiledForks (Origin rootLookup)
open CompilerForkPath (arm)
open Source (Addr)
open LampingReferenceFactor (GraphFor input initial)
open LampingProjection (encode)

/-- The concrete fiber for a compiler-selected fan at a later actual graph.
Every member names a current node and its complete chronological copy word. -/
def AtCut {t : Term} {g : GraphFor t} {ss} (r : Route (LampingReferenceFactor.initial t) g ss)
    (d : Origin) (u w : Addr) : Prop := by
  classical
  let p := NativeFanOriginAddress.site d u w
  exact ∃ x, NativeFanOriginAddress.fanAt 0 (input t) p (NativeFanOriginAddress.index u w) = some x ∧
    (∀ z bs, ((z,bs) ∈ r.fiber x ↔ r.back z = (x,bs)) ∧
      ((z,bs) ∈ r.fiber x → g.net.label z = AG.label .fan (levels bs (p.count .arg)))) ∧
    (r.fiber x = [] ↔ r.extinct x) ∧
    (r.fiber x = [] → ∃ i, Schema.fanCancel i ∈ ss)

theorem compiler_cut {id : Nat} {g : GraphFor t} (r : Route (LampingReferenceFactor.initial t) g ss)
    (fork : rootLookup A t id = some d) (left : u ∈ arm d false) (right : w ∈ arm d true) : AtCut r d u w := by
  classical
  have seed : ∃ x, NativeFanOriginAddress.fanAt 0 (input t) (NativeFanOriginAddress.site d u w)
      (NativeFanOriginAddress.index u w) = some x ∧ (LampingReferenceFactor.initial t).net.label x =
        AG.label .fan ((NativeFanOriginAddress.site d u w).count .arg) := by
    let property (v : Lambda.Term) := ∃ x, NativeFanOriginAddress.fanAt 0 v (NativeFanOriginAddress.site d u w)
      (NativeFanOriginAddress.index u w) = some x ∧ (ActualNet.initial v).net.label x =
        AG.label .fan ((NativeFanOriginAddress.site d u w).count .arg)
    change property (input t)
    rw [show input t = encode t from Lambda.Labelled.erase_initLabels _]
    exact NativeFanOriginAddress.compiled fork left right
  obtain ⟨x,found,lab⟩ := seed
  have sort : ((LampingReferenceFactor.initial t).net.label x).sort = .op .fan := by rw [lab]; rfl
  exact ⟨x,found,fun _ _ => ⟨r.mem_fiber,r.fan_label lab⟩,r.empty_iff _ sort,
    fun e => r.cancel_mem ((r.empty_iff _ sort).mp e)⟩

/-- Both producer trees of any actual native meeting name initial AG fans.
At every finite upstream checkpoint, calculate the complete current fibers
of all those fans, including the copy branch and all level changes. -/
theorem meeting_cuts {g : GraphFor t} (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) raw)
    (live : HistoryOracle.LiveFan raw p n) (trace : GraphTrace (LampingReferenceFactor.initial t) g ss) :
    ∃ r : Route (LampingReferenceFactor.initial t) g ss, ∃ x y,
      BilateralPortAncestry.origin (SourceForkRequests.lookup A t) raw.past p = some x ∧
      BilateralPortAncestry.origin (SourceForkRequests.lookup A t) raw.past n = some y ∧
      ∀ q ∈ x.leaves ++ y.leaves, ∃ id d, SourceForkRequests.lookup A t id = some q ∧
        rootLookup A t id = some d ∧ q.owner = d.owner ∧
        ∀ l ∈ q.left, ∀ v ∈ q.right, ∃ u ∈ arm d false, ∃ w ∈ arm d true,
          l = d.owner ++ .body :: u ∧ v = d.owner ++ .body :: w ∧ AtCut r d u w := by
  obtain ⟨r⟩ := registered trace
  obtain ⟨x,y,hx,hy,all⟩ := NativeFanSemanticCorrespondence.addressed_meeting ct pre live
  refine ⟨r,x,y,hx,hy,?_⟩
  intro q mem
  obtain ⟨id,d,found,fork,owner,uses⟩ := all q mem
  refine ⟨id,d,found,fork,owner,?_⟩
  intro l hl v hv
  obtain ⟨_,u,hu,w,hw,one,two,_⟩ := uses l hl v hv
  exact ⟨u,hu,w,hw,one,two,compiler_cut r fork hu hw⟩

private theorem canonical_passive_fan {K B W V : Type} [FiniteNames K] [FiniteNames B] [FiniteNames W] [FiniteNames V]
    {s : Schema} {k : K → Graph.Label AG.signature} (site : PathSite s k (B := B) (W := W) (V := V))
    (v : K ⊕ s.right.N) (child : (canonical s v).2 = .fanPassive branch) (kind : (site.reduce.label v).sort = .op .fan) :
    (∃ i j, ∃ lt : i < j, s = .fanAction .fan i j lt) ∧ (canonical s v).1 = .inr (.inr ()) := by
  cases v with
  | inl => cases child
  | inr v =>
    cases s with
    | beta | fanCancel | braCancel | croCancel => exact nomatch v
    | croAction | braAction => cases v <;> cases child
    | fanAction f i j lt =>
      cases v with
      | inr _ => cases child
      | inl b =>
        have ff : f = .fan := Kind.op.inj kind
        subst f
        exact ⟨⟨i,j,lt,rfl⟩,rfl⟩

theorem SiteMap.passive_fan {B : Type} [FiniteNames B] {g h : ActualNet B} {s}
    (p : SiteMap s g h) (v : h.Node) (child : (p.back v).2 = .fanPassive branch)
    (kind : (h.net.label v).sort = .op .fan) :
    (∃ i j, ∃ lt : i < j, s = .fanAction .fan i j lt) ∧ (p.back v).1 = p.ends.2 := by
  cases p with
  | atSite k site before after =>
    let cur := after.nodes.invFun v
    have target : (site.reduce.label cur).sort = .op .fan := by
      rw [← after.labels cur,show after.nodes cur = v from after.nodes.right_inv v]
      exact kind
    obtain ⟨tag,side⟩ := canonical_passive_fan site cur child target
    exact ⟨tag,congrArg before.nodes.invFun side⟩

end S8S10.PortOrigin.NativeFanDynamicResiduals
