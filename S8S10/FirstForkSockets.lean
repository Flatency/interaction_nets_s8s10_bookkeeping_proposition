import S8S10.FirstBetaSocketLookup
import S8S10.CompiledForkCells
import S8S10.GroupedSocketBirth
import S8S10.GroupedSocketTotality
import S8S10.GroupedSocketLamping

namespace S8S10.PortOrigin.FirstForkSockets

open Source (Addr subtermAt binderAt)
open Development (Mark Marked)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial run step)
open Compiler.CompiledForks (Origin rootLookup)
open CompilerForkPath (arm)
open GroupedRequestMachine (rootRequest absoluteUses)
open GroupedRequestOrigins (History Request inputUse)
open GroupedLambdaSockets (Axis Shell Sockets unique columns piece locate)
open GroupedSocketBirth (axis)
open LambdaSocketRows (scope)

private theorem lambda_at (s : Marked) (p : Addr) (head : markAt s p = some m)
    (child : markAt s (p ++ [.body]) = some z) :
    ∃ b, subtree s p = some (.lam m b) := by
  induction p generalizing s with
  | nil =>
    cases s <;> simp_all [markAt,subtree]
  | cons e p ih =>
    cases s <;> cases e <;> first | exact ih _ head child | cases head

/-- The body port distinguishes a copied lambda from a node merely bearing a matching name. -/
theorem copy (fire : step (initial t) cut = some s)
    (redex : subtermAt t cut = some (.app (.lam body) actual))
    (use : subtermAt body p = some (.var (p.count .body)))
    (lam : subtermAt actual inner = some (.lam payload)) :
    ∃ b, subtree s (cut ++ (p ++ inner)) =
      some (.lam ⟨(cut ++ [.arg]) ++ inner,[(cut ++ [.fn]) ++ .body :: p]⟩ b) := by
  let base := (cut ++ [.fn]) ++ [.body]
  let arg := cut ++ [.arg]
  have marked := (CompiledForkBeta.initial_subtree t cut).trans (congrArg _ redex)
  change subtree (initial t) cut = some (.app ⟨cut,[]⟩
    (.lam ⟨cut ++ [.fn],[]⟩ (CompiledForkBeta.stamp base body)) (CompiledForkBeta.stamp arg actual)) at marked
  have used : inputUse (CompiledForkBeta.stamp base body) p = some ⟨base ++ p,[]⟩ := by
    simp [inputUse,guard,CompiledForkBeta.stamp_erase,use,CompiledForkBeta.mark_stamp body base p use]
  have observe (q : Addr) (v : Term) (h : subtermAt actual q = some v) :=
    GroupedRequestOrigins.mark_after_beta fire marked used (CompiledForkBeta.mark_stamp actual arg q h)
  have child : subtermAt actual (inner ++ [.body]) = some payload := by
    rw [LampingProjection.descend lam]; cases payload <;> rfl
  apply lambda_at
  · simpa [Lineage.inserted,base,arg,List.append_assoc] using observe inner _ lam
  · simpa only [List.append_assoc] using observe (inner ++ [.body]) _ child

def ticket (d : Origin) (obj p : Addr) : Mark := ⟨obj,[d.owner ++ .body :: p]⟩

theorem member {id : Nat} (fork : rootLookup A t id = some d) (req : rootRequest A t id = some q) :
    m ∈ (axis q (.source obj)).get i ↔ ∃ p ∈ arm d i, m = ticket d obj p := by
  obtain ⟨_,look,owner,_,uses⟩ := GroupedRequestMachine.rootRequest_lexical req
  cases Option.some.inj (look.symm.trans fork)
  have base : q.copyBase (.source obj) = .source obj := rfl
  rw [GroupedSocketBirth.members]
  simp [owner,base,(uses i).1,absoluteUses,arm,History.marks,ticket,Lineage.inserted]
  grind

theorem ticket_bound {id : Nat} (fork : rootLookup A t id = some d) (req : rootRequest A t id = some q)
    (hp : p ∈ arm d i) : binderAt t (d.owner ++ .body :: p) = some d.owner := by
  obtain ⟨_,look,_,_,uses⟩ := GroupedRequestMachine.rootRequest_lexical req
  cases Option.some.inj (look.symm.trans fork)
  apply (uses i).2
  rw [(uses i).1]
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨v,hv,rfl⟩

/-- An actual compiler arm locates its copy, with exact address and history. No socket success is assumed. -/
theorem shell {id : Nat} (fork : rootLookup A t id = some d) (req : rootRequest A t id = some q)
    (atFn : d.owner = cut ++ [.fn]) (redex : subtermAt t cut = some (.app (.lam d.body) actual))
    (lam : subtermAt actual inner = some (.lam payload)) (fire : step (initial t) cut = some s)
    (hp : p ∈ arm d i) :
    ∃ b, let m := ticket d ((cut ++ [.arg]) ++ inner) p
         unique t s m [] = some (cut ++ (p ++ inner),m,b) := by
  obtain ⟨b,shape⟩ := copy fire redex (CompiledForkCells.valid_arm (CompiledForkCells.valid_lookup fork) i p hp) lam
  rw [← atFn] at shape
  exact ⟨b,FirstBetaSocketLookup.first fire (ticket_bound fork req hp) shape⟩


private theorem collect (f : α → Option β) (xs : List α) (all : ∀ x ∈ xs, ∃ y, f x = some y) :
    ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,atX⟩ := all x (.head _)
    obtain ⟨ys,tail⟩ := ih (fun a ha => all a (.tail _ ha))
    exact ⟨y::ys,by simp [atX,tail]⟩

theorem scope_same (hp : p.origin = obj) (hn : n.origin = obj) (a : Addr) : scope p n a = [] := by
  have h : ¬ obj ++ [Branch.body] <+: obj := fun pre => by
    have le := pre.length_le
    simp at le
    omega
  simp [scope,hp,hn,show (obj ++ [Branch.body]).isPrefixOf obj = false from
    Bool.eq_false_iff.mpr (fun yes => h (List.isPrefixOf_iff_prefix.mp yes))]

/-- A shared list of groups with a common source origin has complete windows
    as soon as every actual ticket names a unique lambda anywhere in the state. -/
theorem locate_all (axes : Axis) (pop : ∀ i, (axes.get i) ≠ [])
    (source : ∀ i, ∀ m ∈ axes.get i, m.origin = obj)
    (each : ∀ i, ∀ m ∈ axes.get i, ∃ sh, unique t s m [] = some sh) :
    ∀ i, ∃ rs, locate t s ⟨axes,axes⟩ i = some rs := by
  intro i
  have atRows (p : Mark) (hp : p ∈ axes.get i) : ∃ r, piece t s axes p = some r := by
    obtain ⟨⟨a,b,body⟩,pos⟩ := each i p hp
    have col (j : Bool) : ∃ vs, columns t s p a (axes.get j) = some vs := by
      obtain ⟨ys,go⟩ := collect (fun ticket => unique t s ticket (scope p ticket a)) (axes.get j) (by
        intro n hn
        dsimp only
        rw [scope_same (source _ _ hp) (source _ _ hn)]
        exact each _ _ hn)
      exact ⟨ys.flatMap (fun sh => LambdaSocketRows.leaves [.body] sh.2.2),by simp [columns,go]⟩
    obtain ⟨l,hl⟩ := col false
    obtain ⟨r,hr⟩ := col true
    change columns t s p a axes.first = some l at hl
    change columns t s p a axes.second = some r at hr
    exact ⟨⟨b,⟨l,r⟩⟩,by simp [piece,pos,hl,hr]⟩
  obtain ⟨rs,result⟩ := collect _ _ atRows
  have l : axes.first ≠ [] := pop false
  have r : axes.second ≠ [] := pop true
  exact ⟨rs,by simpa [locate,List.isEmpty_iff,guard,l,r,pop i] using result⟩

/-- Coverage after the first source beta for any split and any lambda in its argument. -/
theorem windows {id : Nat} (fork : rootLookup A t id = some d)
    (atFn : d.owner = cut ++ [.fn]) (redex : subtermAt t cut = some (.app (.lam d.body) actual))
    (lam : subtermAt actual inner = some (.lam payload)) :
    ∃ q s, rootRequest A t id = some q ∧ step (initial t) cut = some s ∧
      let a := axis q (.source ((cut ++ [.arg]) ++ inner))
      ∀ i, ∃ rs, locate t s ⟨a,a⟩ i = some rs := by
  obtain ⟨q,s,req,fire,_⟩ := CompiledForkBeta.initial_fork_copy fork atFn redex lam
  refine ⟨q,s,req,fire,locate_all (obj := (cut ++ [.arg]) ++ inner) _ ?_ ?_ ?_⟩
  · intro i
    obtain ⟨p,hp⟩ := CompiledForkCells.populated (CompiledForkCells.valid_lookup fork) i
    exact List.ne_nil_of_mem ((member fork req).mpr ⟨p,hp,rfl⟩)
  · intro i m hm
    obtain ⟨p,_,rfl⟩ := (member fork req).mp hm
    rfl
  · intro i m hm
    obtain ⟨p,hp,rfl⟩ := (member fork req).mp hm
    obtain ⟨b,hit⟩ := shell fork req atFn redex lam fire hp
    exact ⟨_,hit⟩

/-- On the native fronts of that copy the very same table has both readings.
    The graph reading uses Flatency's initial access paths transported along the source step. -/
theorem reports {id : Nat} (ct : t.Closed) (fork : rootLookup A t id = some d)
    (atFn : d.owner = cut ++ [.fn]) (redex : subtermAt t cut = some (.app (.lam d.body) actual))
    (lam : subtermAt actual inner = some (.lam payload))
    (lhs : FrozenSocketOrigins.locate g l = some (.object (.node .lam (.source ((cut ++ [.arg]) ++ inner)))))
    (rhs : FrozenSocketOrigins.locate g r = some orig)
    (moving : orig.request = rootRequest A t id) :
    ∃ w, GroupedLambdaSockets.reports GroupedLambdaSockets.At t g (GroupedSocketBirth.pair l r) [cut] w ∧
      GroupedLambdaSockets.reports GroupedSocketLamping.Graph t g (GroupedSocketBirth.pair l r) [cut] w := by
  obtain ⟨q,s,req,fire,all⟩ := windows fork atFn redex lam
  have decode := GroupedSocketBirth.native lhs rhs (moving.trans req)
  have ran : run (initial t) [cut] = some s := by simp [run,fire]
  obtain ⟨w,table⟩ := (GroupedSocketTotality.reports_iff ct decode).mpr
    ⟨⟨_,ran⟩,fun i => by obtain ⟨rows,look⟩ := all i; exact ⟨[cut],[],s,rows,rfl,ran,look⟩⟩
  exact ⟨w,table,(GroupedSocketLamping.reports_iff ct).mpr table⟩

end S8S10.PortOrigin.FirstForkSockets
