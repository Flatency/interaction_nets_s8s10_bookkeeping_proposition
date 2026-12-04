import S8S10.CompiledForkCells
import S8S10.BilateralPortAncestry
import S8S10.LampingProjection
import Lamping.Lamping.InitialBoundAccess

namespace S8S10.PortOrigin.NativeFanOriginAddress

open Lamping
open Lambda (Step Path binderDepth)
open AG.InitialOffsets (FreeOccurrence)
open LampingProjection (encode direction)
open Compiler.CompiledForks (Origin rootLookup)
open CompilerForkPath (arm)
open Source (Addr)

/-- The syntax position at which two occurrences first diverge. -/
def common : Path → Path → Path
  | x :: xs,y :: ys => if x = y then x :: common xs ys else []
  | _,_ => []

def OppositeChildren (path l r : Path) : Prop :=
  (l[path.length]? = some .fn ∧ r[path.length]? = some .arg) ∨
    (l[path.length]? = some .arg ∧ r[path.length]? = some .fn)

private theorem common_shared {t : Lambda.Term} {k : Nat} (p q : FreeOccurrence t k)
    (different : p.path ≠ q.path) :
    let path := common p.path q.path
    ∃ f a, Lambda.subtermAt t path = some (.app f a) ∧ AG.free f (k+binderDepth path) ∧
      AG.free a (k+binderDepth path) ∧ OppositeChildren path p.path q.path := by
  induction p with
  | leaf i => cases q; exact (different rfl).elim
  | @lambda b k p ih =>
    cases q with
    | lambda q =>
      have d := ih q (fun eq => different (congrArg (Step.body :: ·) eq))
      have offset (i : Nat) : k + 1 + i = k + (i + 1) := by omega
      simpa [common,FreeOccurrence.path,Lambda.subtermAt,binderDepth,OppositeChildren,offset] using d
  | @function f k a p ih =>
    cases q with
    | function _ q =>
      simpa [common,FreeOccurrence.path,Lambda.subtermAt,binderDepth,OppositeChildren] using
        ih q (fun eq => different (congrArg (Step.fn :: ·) eq))
    | argument _ q => exact ⟨f,a,rfl,p.free,q.free,.inl ⟨rfl,rfl⟩⟩
  | @argument f a k p ih =>
    cases q with
    | argument _ q =>
      simpa [common,FreeOccurrence.path,Lambda.subtermAt,binderDepth,OppositeChildren] using
        ih q (fun eq => different (congrArg (Step.arg :: ·) eq))
    | function _ q => exact ⟨f,a,rfl,q.free,p.free,.inr ⟨rfl,rfl⟩⟩

private def underLambda (n : Nat) (b : Lambda.Term) (x : (AG.encode n b).N) :
    {y : (AG.encode n (.lam b)).N // (AG.encode n (.lam b)).net.label y = (AG.encode n b).net.label x} := by
  dsimp only [AG.encode]
  by_cases h : AG.free b 0
  · rw [dif_pos h]
    exact ⟨.inr x,rfl⟩
  · rw [dif_neg h]
    exact ⟨.inr x,rfl⟩

/-- Resolve a source application and its free index directly to a concrete
node in the dependent node type of Flatency's whole recursively glued net. -/
def fanAt (n : Nat) : (t : Lambda.Term) → Path → Nat → Option (AG.encode n t).N
  | .var _,_,_ => none
  | .lam b,.body :: p,k => (fanAt n b p k).map (fun x => (underLambda n b x).val)
  | .app f a,[],k => if ha : AG.free a k then
      if hf : AG.free f k then some (.inl (.inr (.inr ⟨⟨k,ha⟩,hf⟩))) else none else none
  | .app f _,.fn :: p,k => (fanAt n f p k).map (fun x => .inr (.inl x))
  | .app _ a,.arg :: p,k => (fanAt (n+1) a p k).map (fun x => .inr (.inr x))
  | _,_,_ => none

theorem fanAt_site {t : Lambda.Term} (site : Lambda.subtermAt t p = some (.app f a))
    (left : AG.free f k) (right : AG.free a k) (n : Nat) :
    ∃ v, fanAt n t p k = some v ∧ (AG.encode n t).net.label v = AG.label .fan (n + p.count .arg) := by
  induction p generalizing t n with
  | nil =>
    have eq : t = .app f a := by simpa only [Lambda.subtermAt,Option.some.injEq] using site
    subst t
    exact ⟨.inl (.inr (.inr ⟨⟨k,right⟩,left⟩)),by simp [fanAt,right,left],rfl⟩
  | cons e p ih =>
    cases t with
    | var j => cases e <;> cases site
    | lam b =>
      cases e with
      | fn | arg => cases site
      | body =>
        obtain ⟨v,hit,label⟩ := ih site n
        exact ⟨(underLambda n b v).val,by simp [fanAt,hit],by simpa using (underLambda n b v).property.trans label⟩
    | app x y =>
      cases e with
      | body => cases site
      | fn =>
        obtain ⟨v,hit,label⟩ := ih site n
        exact ⟨.inr (.inl v),by simp [fanAt,hit],by simpa using label⟩
      | arg =>
        obtain ⟨v,hit,label⟩ := ih site (n+1)
        exact ⟨.inr (.inr v),by simp [fanAt,hit],by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using label⟩

private theorem occurrence {id : Nat} (fork : rootLookup A t id = some d) (use : v ∈ arm d side) :
    ∃ x : FreeOccurrence (encode d.body) 0, x.path = v.map direction := by
  have valid := CompiledForkCells.valid_arm (CompiledForkCells.valid_lookup fork) side v use
  have depth (p : Addr) : binderDepth (p.map direction) = p.count .body := by
    induction p with
    | nil => rfl
    | cons b p ih => cases b <;> simp [direction,binderDepth,ih]
  apply AG.InitialOffsets.freeOccurrence_of_lookup
  rw [LampingProjection.lookup,valid,Nat.zero_add,depth]
  rfl

def site (d : Origin) (l r : Addr) : Path := d.owner.map direction ++ .body :: common (l.map direction) (r.map direction)

def index (l r : Addr) := binderDepth (common (l.map direction) (r.map direction))

theorem sharing_site {id : Nat} (fork : rootLookup A t id = some d)
    (left : l ∈ arm d false) (right : r ∈ arm d true) :
    ∃ f a, Lambda.subtermAt (encode t) (site d l r) = some (.app f a) ∧ AG.free f (index l r) ∧
      AG.free a (index l r) ∧ OppositeChildren (common (l.map direction) (r.map direction)) (l.map direction) (r.map direction) := by
  obtain ⟨x,hx⟩ := occurrence fork left
  obtain ⟨y,hy⟩ := occurrence fork right
  have different : x.path ≠ y.path := by
    intro eq
    have words := hx.symm.trans (eq.trans hy)
    have inverse (p : Addr) : LampingProjection.address (p.map direction) = p := by
      induction p with
      | nil => rfl
      | cons b p ih => cases b <;> exact congrArg (_ :: ·) ih
    have equal := (inverse l).symm.trans ((congrArg LampingProjection.address words).trans (inverse r))
    exact (CompiledForkCells.valid_lookup fork).separate _ left (equal ▸ right)
  obtain ⟨f,a,split,usedFn,usedArg,opposite⟩ := common_shared x y different
  rw [hx,hy] at split usedFn usedArg opposite
  have body := (LampingProjection.lookup t d.owner).trans (congrArg (Option.map encode) (CompiledForkCells.valid_lookup fork).lambda)
  have atSite : Lambda.subtermAt (encode t) (site d l r) = some (.app f a) := by
    rw [site,Lambda.subtermAt_append,body]
    exact split
  exact ⟨f,a,atSite,by simpa only [Nat.zero_add,index] using usedFn,
    by simpa only [Nat.zero_add,index] using usedArg,opposite⟩

/-- Every crossing between the two arms of any physical compiler fork
identifies its actual AG fan and its printed numeric level in the initial
graph. Two different use pairs of a grouped arm may have different sites. -/
theorem compiled {id : Nat} (fork : rootLookup A t id = some d)
    (left : l ∈ arm d false) (right : r ∈ arm d true) :
    ∃ z, fanAt 0 (encode t) (site d l r) (index l r) = some z ∧
      (AG.ActualNet.initial (encode t)).net.label z = AG.label .fan ((site d l r).count .arg) := by
  obtain ⟨f,a,atSite,usedFn,usedArg,_⟩ := sharing_site fork left right
  simpa only [Nat.zero_add] using fanAt_site atSite usedFn usedArg 0

/-- The function route enters the O socket. The argument route first
crosses the bracket and enters the star socket of the very same fan. -/
def Routes (f a : Lambda.Term) (k level : Nat) (hf : AG.free f k) (ha : AG.free a k) : Prop :=
  let patch := AG.appPatch level f a
  let fan : AG.AppNodes f a := .inr (.inr ⟨⟨k,ha⟩,hf⟩)
  let incoming : AG.Endpoint patch := .inr (.inl (.inr (.inl (.inr ⟨k,hf⟩))))
  let bracket : AG.Endpoint patch := .inl ⟨.inr (.inl ⟨k,ha⟩),.inl ()⟩
  let outgoing : AG.Endpoint patch := .inl ⟨fan,.inl ()⟩
  patch.wire incoming = .inl ⟨fan,.inr false⟩ ∧ patch.wire bracket = .inl ⟨fan,.inr true⟩ ∧
  ∀ c, let left := AG.initialFunctionFV level f a ⟨k,hf⟩ c
       let right := AG.initialArgumentFV level f a ⟨k,ha⟩ c
       left.2.edges = [incoming,outgoing] ∧
       right.2.edges = [.inr (.inl (.inr (.inr (.inr ⟨k,ha⟩)))),bracket,outgoing] ∧
       left.1 = AG.InitialOffsets.fanAt level false c ∧
       right.1 = AG.InitialOffsets.fanAt level true (AG.InitialOffsets.braAt level c)

private theorem routes (f a : Lambda.Term) (k level : Nat) (hf : AG.free f k) (ha : AG.free a k) : Routes f a k level hf ha := by
  dsimp only [Routes]
  refine ⟨?_,?_,?_⟩
  · simp [AG.appPatch,AG.appMate,ha]
  · simp [AG.appPatch,AG.appMate,hf]
  · intro c
    dsimp only [AG.initialFunctionFV,AG.initialArgumentFV]
    rw [dif_pos ha,dif_pos hf]
    exact ⟨rfl,rfl,rfl,rfl⟩

def Addressed (t : Term) (d : Origin) (l r : Addr) : Prop :=
    let word := site d l r
    let k := index l r
    ∃ (z : (AG.encode 0 (encode t)).N) (f a : Lambda.Term) (hf : AG.free f k) (ha : AG.free a k),
      fanAt 0 (encode t) word k = some z ∧ (AG.ActualNet.initial (encode t)).net.label z = AG.label .fan (word.count .arg) ∧
      Lambda.subtermAt (encode t) word = some (.app f a) ∧
      OppositeChildren (common (l.map direction) (r.map direction)) (l.map direction) (r.map direction) ∧
      Routes f a k (word.count .arg) hf ha

/-- For each cross-arm pair recover the full AG node and the labelled
physical subpaths on its two inputs at its actual syntax address. -/
theorem compiled_routes {id : Nat} (fork : rootLookup A t id = some d)
    (left : l ∈ arm d false) (right : r ∈ arm d true) : Addressed t d l r := by
  obtain ⟨f,a,split,hf,ha,sides⟩ := sharing_site fork left right
  obtain ⟨z,found,label⟩ := compiled fork left right
  exact ⟨z,f,a,hf,ha,found,label,split,sides,routes ..⟩

private theorem residuals (l r : Path) : (∃ a, l = common l r ++ a) ∧ ∃ b, r = common l r ++ b := by
  induction l generalizing r with
  | nil => exact ⟨⟨[],rfl⟩,⟨r,rfl⟩⟩
  | cons x xs ih =>
    cases r with
    | nil => exact ⟨⟨_,rfl⟩,⟨[],rfl⟩⟩
    | cons y ys =>
      by_cases eq : x = y
      · subst y
        obtain ⟨⟨a,ha⟩,b,hb⟩ := ih ys
        exact ⟨⟨a,by simpa [common] using congrArg (x :: ·) ha⟩,
          ⟨b,by simpa [common] using congrArg (x :: ·) hb⟩⟩
      · simp [common,eq]

def Under (p l : Path) (s : Step) := ∃ rest, l = p ++ s :: rest

private theorem under_iff (pre : ∃ rest, l = p ++ rest) (s : Step) : Under p l s ↔ l[p.length]? = some s := by
  obtain ⟨rest,rfl⟩ := pre
  cases rest with
  | nil => simp [Under]
  | cons x xs => simp [Under]

private theorem common_append (p l r : Path) : common (p ++ l) (p ++ r) = p ++ common l r := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [common,ih]

/-- One printed fan address works for a complete native fork exactly when
its two actual use groups lie below opposite children at that address. -/
theorem one_site_iff {id : Nat} (fork : rootLookup A t id = some d) (p : Path) :
    (∀ l ∈ arm d false, ∀ r ∈ arm d true, common (l.map direction) (r.map direction) = p) ↔
      ((∀ l ∈ arm d false, Under p (l.map direction) .fn) ∧ (∀ r ∈ arm d true, Under p (r.map direction) .arg) ∨
       (∀ l ∈ arm d false, Under p (l.map direction) .arg) ∧ (∀ r ∈ arm d true, Under p (r.map direction) .fn)) := by
  constructor
  · intro same
    have across (l) (hl : l ∈ arm d false) (r) (hr : r ∈ arm d true) :
        (Under p (l.map direction) .fn ∧ Under p (r.map direction) .arg) ∨
        (Under p (l.map direction) .arg ∧ Under p (r.map direction) .fn) := by
      obtain ⟨_,_,_,_,_,edges⟩ := sharing_site fork hl hr
      have parts := residuals (l.map direction) (r.map direction)
      rw [same l hl r hr] at edges parts
      simpa only [under_iff parts.1,under_iff parts.2] using edges
    have exclusive {l s v} (h : Under p l s) (other : Under p l v) : s = v := by
      obtain ⟨tail,rfl⟩ := h
      obtain ⟨rest,eq⟩ := other
      exact (List.cons.inj (List.append_cancel_left eq)).1
    obtain ⟨l,hl⟩ := CompiledForkCells.populated (CompiledForkCells.valid_lookup fork) false
    obtain ⟨r,hr⟩ := CompiledForkCells.populated (CompiledForkCells.valid_lookup fork) true
    rcases across l hl r hr with ⟨lf,ra⟩ | ⟨la,rf⟩
    · left
      exact ⟨fun v hv => (across v hv r hr).elim And.left (fun bad => nomatch exclusive ra bad.2),
        fun v hv => (across l hl v hv).elim And.right (fun bad => nomatch exclusive lf bad.1)⟩
    · right
      exact ⟨fun v hv => (across v hv r hr).elim (fun bad => nomatch exclusive rf bad.2) And.left,
        fun v hv => (across l hl v hv).elim (fun bad => nomatch exclusive la bad.1) And.right⟩
  · intro groups l hl r hr
    rcases groups with ⟨left,right⟩ | ⟨left,right⟩ <;>
      obtain ⟨a,one⟩ := left l hl <;> obtain ⟨b,two⟩ := right r hr <;> simp [one,two,common_append,common]

end S8S10.PortOrigin.NativeFanOriginAddress
