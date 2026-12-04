import S8S10.GeneralPortReference
import S8S10.FrozenRequestInhabited

namespace S8S10.PortOrigin.BilateralSiblingBinding

open GroupedRequestOrigins (History Request)
open SocketCausality (Tree)
open ProducerBindingTransport (Key)
open FrozenSocketOrigins (locate Origin)
open Development (Mark Marked)
open FiniteSourceHistory (initial run step)
open BinderSocketBirth (Pins Window)
open SourceReportSchedules (Selects)
open VariablePortReference (owner)

structure Site where
  lam : Tree
  moving : Tree
  splitter : Tree
  side : Bool

abbrev lamOut (slot : Nat) (l r : Tree) := Tree.output (actionOf .lam .dupNeg false) slot l r
def Site.p (d : Site) := lamOut 2 d.lam d.moving
def Site.row (d : Site) (b : Bool) := CommResidualPorts.out d.p d.splitter b.toNat
def Site.key (d : Site) : Key :=
  (lamOut 2 (lamOut (!d.side).toNat d.lam d.moving) (d.row d.side), d.row (!d.side))

/-- The lambda and splitter describe the same old source binder. Their
    common history may already contain copies. Singleton marks are required
    for the two copied binders, with no restriction on the two groups of
    uses of the old splitter. -/
structure OriginAt (g : Net Tag) (d : Site) where
  object : History
  request : Request
  fork : Request
  start : Origin
  oldLambda : locate g d.lam = some (.object (.node .lam object))
  moving : locate g d.moving = some start
  req : start.request = some request
  splitter : locate g d.splitter = some (.object (.splitter fork))
  same : fork.owner = object
  left : Mark
  right : Mark
  left_eq : (request.through d.side object).marks = [left]
  right_eq : (request.through (!d.side) object).marks = [right]

private def args (f : Request) (m : Mark) : Branches (List Mark) :=
  ⟨f.uses.first.map (fun u => ⟨u,m.copies⟩),f.uses.second.map (fun u => ⟨u,m.copies⟩)⟩

private theorem arm_args (f : Request) (m : Mark) (i : Bool) :
    (args f m).get i = (f.uses.get i).map (fun u => ⟨u,m.copies⟩) := by cases i <;> rfl

def OriginAt.pins (a : OriginAt g d) : Pins := ⟨a.left,a.right,args a.fork a.left,args a.fork a.right,none⟩

private theorem lambda_outputs (lp : locate g l = some (.object (.node .lam h)))
    (rp : locate g r = some o) (req : o.request = some q) (b : Bool) :
    locate g (lamOut 2 l r) = some (.front (.node .lam h) 0 q) ∧
    locate g (lamOut b.toNat l r) = some (.object (.node .lam (q.through b h))) := by
  cases q with
  | mk caller cut arms =>
    cases arms
    cases b <;>
      simp only [locate,lp,rp,bind,Option.bind,FrozenSocketOrigins.birth,
        show ((actionOf .lam .dupNeg false).positive == Tag.dupPos) = false from rfl,
        Bool.false_eq_true,↓reduceIte,req] <;> exact ⟨rfl,rfl⟩

private def rowReq (q f : Request) (i : Bool) : Request := {f with owner := q.through i f.owner}

/-- The earlier positive request occurs strictly inside the new caller
    history. The native rule for narrowing a copied interval therefore
    leaves the sibling object intact. -/
private theorem base_sibling (q f : Request) (i j : Bool) (h : History) :
    (rowReq q f i).copyBase (q.through j h) = q.through j h := by
  have neq : q.owner ≠ q.through i f.owner := by
    intro eq
    have small : sizeOf q.owner < sizeOf (q.through i f.owner) := by
      simp [Request.through]; omega
    exact (Nat.ne_of_lt small) (congrArg sizeOf eq)
  simp [rowReq,Request.copyBase,Request.through,History.intervalBase] at neq ⊢
  simp [neq]

theorem OriginAt.decoded (a : OriginAt g d) :
    BinderSocketBirth.decode t g d.key = some a.pins := by
  obtain ⟨old,obj⟩ := lambda_outputs a.oldLambda a.moving a.req (!d.side)
  have row (b : Bool) : locate g (d.row b) = some (.object (.splitter (rowReq a.request a.fork b))) :=
    CommResidualPorts.negative old rfl a.splitter b
  have h := (lambda_outputs obj (row d.side) (q := rowReq a.request a.fork d.side) rfl false).1
  let s : IntervalSocketResiduals.Socket := ⟨rowReq a.request a.fork d.side,a.request.through (!d.side) a.object⟩
  let b : IntervalSocketResiduals.Base s := ⟨a.left,a.right,by simpa [s,rowReq,a.same] using a.left_eq,
      by simpa [s,base_sibling] using a.right_eq⟩
  have base : IntervalSocketResiduals.base s = some b := by
    unfold IntervalSocketResiduals.base
    have hc := b.caller_eq
    have ho := b.object_eq
    split <;> first | rfl | grind
  unfold BinderSocketBirth.decode Site.key
  rw [h,row (!d.side)]
  change (do
    let b ← IntervalSocketResiduals.base s
    return Pins.mk b.caller b.object ⟨b.uses false,b.uses true⟩
      ⟨(a.request.through (!d.side) a.fork.owner).marks.flatMap (fun o => (a.fork.uses.get false).map (fun p => ⟨p,o.copies⟩)),
       (a.request.through (!d.side) a.fork.owner).marks.flatMap (fun o => (a.fork.uses.get true).map (fun p => ⟨p,o.copies⟩))⟩ none) = some a.pins
  rw [base,a.same,a.right_eq]
  simp [b,s,OriginAt.pins,IntervalSocketResiduals.Base.uses,args,rowReq,Branches.get]

private theorem col_source (a : OriginAt g d) (mem : x ∈ a.pins.vars.get j) :
    x.copies = a.right.copies ∧ ∃ v ∈ a.fork.uses.get j, x.origin = v := by
  change x ∈ (args a.fork a.right).get j at mem
  rw [arm_args] at mem
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨rfl,v,h,rfl⟩

private theorem in_arm (xs : Branches (List α)) (mem : x ∈ xs.get i) : x ∈ xs.first ++ xs.second := by
  cases i <;> simp_all [Branches.get]

private theorem from_cols (a : OriginAt g d) (mem : x ∈ a.pins.cols) : ∃ j, x ∈ a.pins.vars.get j := by
  rcases List.mem_append.mp mem with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem OriginAt.lexical (a : OriginAt g d) (input : Readback.graphInput? (graphOf g) = some t)
    (mem : x ∈ a.pins.vars.get j) : Source.binderAt t x.origin = some a.right.origin := by
  obtain ⟨_,v,h,orig⟩ := col_source a mem
  have fk : FrozenRequestBinding.Lexical t a.fork := FrozenRequestBinding.located input a.splitter
  have rt : a.right.origin = FrozenRequestBinding.base a.object := by
    have mem : a.right ∈ (a.request.through (!d.side) a.object).marks := by simp [a.right_eq]
    exact (FrozenRequestBinding.base_mark _ mem).trans (FrozenRequestBinding.base_through ..)
  simpa [orig,a.same,rt] using fk j v h

private theorem aligned (a : OriginAt g d) (t : Term) : BinderBirthRectangle.aligned a.pins t = true := by
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨j,h⟩ := from_cols a mem
  simp [(col_source a h).1,OriginAt.pins]

private theorem eligible (a : OriginAt g d) (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (ran : run (initial t) ps = some s) (w : Window a.pins s cut) (mem : x ∈ a.pins.vars.get j) :
    BinderBirthRectangle.qualifies a.pins s x = true := by
  rw [BinderBirthRectangle.eligible ct ran w (aligned a t) (in_arm _ mem)]
  simp [BinderBirthRectangle.lexical,a.lexical input mem,OriginAt.pins,Pins.accepts]

/-- The order and multiplicities in the rectangle come from the splitter's
    group lists. A source beta is needed to expose the marks, but its
    proposed binding answers are never hypotheses. -/
def OriginAt.rectangle (a : OriginAt g d) := BinderBirthRectangle.table a.pins (fun _ => true)

theorem OriginAt.exact_table (a : OriginAt g d) (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (ran : run (initial t) ps = some s) (w : Window a.pins s cut) (fire : step s cut = some u) :
    a.pins.after (owner u) = a.rectangle := by
  rw [BinderBirthRectangle.factor ran w fire]
  funext i j
  simp only [rectangle,BinderBirthRectangle.table]
  rw [List.filter_eq_self.mpr (fun x mem => eligible a ct input ran w mem),List.filter_eq_self.mpr (fun _ _ => rfl)]

theorem OriginAt.choices (a : OriginAt g d) (input : Readback.graphInput? (graphOf g) = some t) :
    BindingChoice.select a.rectangle = some b ↔ b = false := by
  rw [rectangle,BinderBirthRectangle.selection]
  refine ⟨And.left,fun h => ⟨h,?_,?_⟩⟩
  · intro i
    have pop := (FrozenRequestInhabited.branches input a.moving a.req a.splitter false i).2
    change (args a.fork a.left).get i ≠ []
    rw [arm_args]
    obtain ⟨v,h⟩ := List.exists_mem_of_ne_nil _ pop
    exact List.ne_nil_of_mem (List.mem_map_of_mem h)
  · intro j
    obtain ⟨v,mem⟩ := List.exists_mem_of_ne_nil _ (FrozenRequestInhabited.branches input a.moving a.req a.splitter false j).2
    refine ⟨⟨v,a.right.copies⟩,?_,rfl⟩
    change _ ∈ (args a.fork a.right).get j
    rw [arm_args]
    exact List.mem_map.mpr ⟨v,mem,rfl⟩

/-- The marked arguments and their binders both occur in the reduct, and
    the actual owner of every residual variable in every cell is the
    corresponding newly copied lambda. -/
theorem OriginAt.binding (a : OriginAt g d) (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (ran : run (initial t) ps = some s) (w : Window a.pins s cut) (fire : step s cut = some u)
    (row : m ∈ a.pins.uses.get i) (col : x ∈ a.pins.vars.get j) :
    (∃ b, RepeatedSource.markAt u b = some (Lineage.inserted m a.right)) ∧
    (∃ v, RepeatedSource.markAt u v = some (Lineage.inserted m x)) ∧
    owner u (Lineage.inserted m x) = some (Lineage.inserted m a.right) := by
  obtain ⟨ob,vx,birth⟩ := BinderSocketBirth.residual ran w fire (in_arm _ row) (in_arm _ col)
  refine ⟨ob,vx,?_⟩
  have before := Bool.and_eq_true_iff.mp (eligible a ct input ran w col)
  rw [beq_iff_eq.mp before.2] at birth
  have away : ¬ MarkedScopeOrder.path a.right <+: MarkedScopeOrder.path m := by
    obtain ⟨v,_,atM⟩ := w.rows _ (in_arm _ row)
    obtain ⟨v',_,atB,_⟩ := w.binder
    change ¬ MarkedScopeOrder.path a.pins.object <+: _
    rw [MarkedScopeOrder.prefix_iff (MarkedScopeOrder.reachable (FiniteSourceHistory.reach_of_run ran))
        ((DynamicBinderPorts.under w.redex (.arg :: v')).trans atB)
        ((DynamicBinderPorts.under w.redex (.fn :: .body :: v)).trans atM)]
    simp
  simpa only [Option.map_some,SourceCopyOwner.copiedOwner,show a.pins.object = a.right from rfl,if_neg away] using birth

/-- The only remaining condition for this birth reader on the specified
    native producers is a source window. Neither four-cell occupancy nor
    any candidate pairing bit needs an independent witness. -/
theorem OriginAt.birth_iff (a : OriginAt g d) (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t) :
    Selects BinderSocketBirth.computed t g d.key b ↔
      b = false ∧ ∃ ps cut s, run (initial t) ps = some s ∧ Nonempty (Window a.pins s cut) := by
  constructor
  · rintro ⟨xs,z,read,bit⟩
    obtain ⟨_,ps,cut,s,u,got,_,ran,⟨win⟩,fire,rfl⟩ := (BinderSocketBirth.computed_iff ct).mp read
    cases Option.some.inj (a.decoded.symm.trans got)
    rw [a.exact_table ct input ran win fire] at bit
    exact ⟨(a.choices input).mp bit,ps,cut,s,ran,⟨win⟩⟩
  · rintro ⟨rfl,ps,cut,s,ran,⟨win⟩⟩
    obtain ⟨_,fire⟩ := CompiledForkBeta.step_here win.redex
    exact ⟨_,_,(BinderSocketBirth.computed_iff ct).mpr ⟨_,ps,cut,_,_,a.decoded,rfl,ran,⟨win⟩,fire,rfl⟩,
      a.exact_table ct input ran win fire ▸ (a.choices input).mpr rfl⟩

theorem OriginAt.combined (a : OriginAt g d) (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (ran : run (initial t) ps = some s) (win : Nonempty (Window a.pins s cut)) :
    ∀ b, Selects GeneralPortReference.meaning t g d.key b ↔ b = false := by
  obtain ⟨xs,w,born,pick⟩ := (a.birth_iff ct input).mpr ⟨rfl,ps,cut,s,ran,win⟩
  have early : BinderSubtreeReference.reports t g d.key xs w := .inl (.inl (.inr born))
  have chosen : Selects GeneralPortReference.meaning t g d.key false :=
    PositiveReportSupport.comm_iff.mpr ⟨xs,w,.inl (.inl (.inl (.inl (.inl (.inl (.inl early)))))),pick⟩
  exact fun _ => ⟨fun other => PositiveReportSupport.consistent _ other chosen,fun h => h ▸ chosen⟩

end S8S10.PortOrigin.BilateralSiblingBinding

