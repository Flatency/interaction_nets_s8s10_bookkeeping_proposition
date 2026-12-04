import S8S10.DynamicBinderSearch

namespace S8S10.PortOrigin.DynamicBinderKey

open Source (Addr)
open Development (Mark)
open DynamicBinderPorts (Fork Label)
open DynamicBinderAncestry (Derives lamOut commOut lappOut inputs tag negative_tag)
open SocketCausality (Tree feasible atNode)
open Schedule (Steps)

/-- The original divider and only the substitutions that changed this
    request. Passing through a lambda body or frozen application adds none. -/
inductive Request where
  | lexical (owner divider : Addr)
  | copy (byRequest : Request) (arm : Bool) (object : Request)
  deriving DecidableEq, Repr

inductive Binder where
  | lexical (owner : Addr)
  | copy (byRequest : Request) (arm : Bool) (object : Binder)
  deriving DecidableEq, Repr

def Request.read (t : Term) : Request → Option Fork
  | .lexical owner divider => do
    let left ← Compiler.CompiledForks.predecessor t owner divider
    return ⟨⟨owner,[]⟩,⟨⟨left,[]⟩,⟨divider,[]⟩⟩⟩
  | .copy mover i obj => do return (← obj.read t).copy ((← mover.read t).uses.get i)

def Binder.read (t : Term) : Binder → Option Mark
  | .lexical a => some ⟨a,[]⟩
  | .copy mover i obj => do return Lineage.inserted ((← mover.read t).uses.get i) (← obj.read t)

inductive End where
  | object (b : Binder)
  | request (q : Request)
  | front (b : Binder) (q : Request)
  deriving DecidableEq, Repr

/-- Project producer actions and output slots without reading either
    physical records or source snapshots. Only moving arms at a real copy
    enter the result. The unprojected parser still checks producer roles. -/
def project : Tree → Option End
  | .input (.lambda p) => some (.object (.lexical p))
  | .input (.fork p cut) => some (.request (.lexical p cut))
  | .input _ => none
  | .output a i x y => do
    let .request n ← project y | none
    if a = actionOf .lapp .dupNeg false then
      if i = 2 ∨ i = 3 then return .request n else none
    else if a = actionOf .lam .dupNeg false then
      if i = 3 then return .request n
      let .object b ← project x | none
      match i with
      | 0 => return .object (.copy n false b)
      | 1 => return .object (.copy n true b)
      | 2 => return .front b n
      | _ => none
    else if a = actionOf .dupPos .dupNeg false then
      let .front _ q ← project x | none
      match i with
      | 0 => return .request (.copy q false n)
      | 1 => return .request (.copy q true n)
      | _ => none
    else none

private def Agrees (t : Term) (x : Tree) : Label → Prop
  | .object m => ∃ b, project x = some (.object b) ∧ b.read t = some m
  | .fork f | .moving f => ∃ q, project x = some (.request q) ∧ q.read t = some f
  | .front m f => ∃ b q, project x = some (.front b q) ∧ b.read t = some m ∧ q.read t = some f

private theorem req_iff : Agrees t x (.negative k f) ↔
    ∃ q, project x = some (.request q) ∧ q.read t = some f := by cases k <;> rfl

private theorem agrees (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (h : Derives r.initialNet x l) (ok : feasible r.initialNet x (tag l) = true) : Agrees t x l := by
  have lam : actionOf .lam .dupNeg false ≠ actionOf .lapp .dupNeg false := by decide
  have fan : actionOf .dupPos .dupNeg false ≠ actionOf .lapp .dupNeg false := by decide
  have fanLam : actionOf .dupPos .dupNeg false ≠ actionOf .lam .dupNeg false := by decide
  induction h with
  | lam a => exact ⟨.lexical a,rfl,rfl⟩
  | @fork a cut l h left right =>
    obtain ⟨prior,rfl⟩ := SocketCausality.singleton_name ct pre ok left right
    exact ⟨.lexical a h,rfl,by simp [Request.read,prior]⟩
  | copyLam _ k _ i ih jh =>
    obtain ⟨b,obj,mark⟩ := ih (inputs ok).1
    obtain ⟨q,req,rows⟩ := req_iff.mp (jh ((negative_tag ..) ▸ (inputs ok).2))
    exact ⟨.copy q i b,by cases i <;> simp [lamOut,project,lam,obj,req],by simp [Binder.read,rows,mark]⟩
  | binder _ k _ ih jh =>
    obtain ⟨b,obj,mark⟩ := ih (inputs ok).1
    obtain ⟨q,req,rows⟩ := req_iff.mp (jh ((negative_tag ..) ▸ (inputs ok).2))
    exact ⟨b,q,by simp [lamOut,project,lam,obj,req],mark,rows⟩
  | body _ k _ _ jh =>
    obtain ⟨q,req,rows⟩ := req_iff.mp (jh ((negative_tag ..) ▸ (inputs ok).2))
    exact ⟨q,by simp [lamOut,project,lam,req],rows⟩
  | lapp k _ i ih =>
    obtain ⟨q,req,rows⟩ := req_iff.mp (ih ((negative_tag ..) ▸ (inputs ok).2))
    exact ⟨q,by cases i <;> simp [lappOut,project,req],rows⟩
  | copyFork _ k _ i ih jh =>
    obtain ⟨_,q,pos,_,rows⟩ := ih (inputs ok).1
    obtain ⟨z,neg,cols⟩ := req_iff.mp (jh ((negative_tag ..) ▸ (inputs ok).2))
    exact req_iff.mpr ⟨.copy q i z,by cases i <;> simp [commOut,project,fan,fanLam,pos,neg],
      by simp [Request.read,rows,cols]⟩

structure Key where
  binder : Binder
  rows : Request
  cols : Request
  deriving DecidableEq, Repr

def key (r : RefState) (p n : Nat) : Option Key := do
  let .front b row ← project (← atNode r p .dupPos) | none
  let .request col ← project (← atNode r n .dupNeg) | none
  return ⟨b,row,col⟩

def Key.read (key : Key) (t : Term) : Option DynamicBinderContact.Description := do
  return ⟨← key.binder.read t,← key.rows.read t,← key.cols.read t⟩

theorem recovered (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (site : DynamicBinderMeeting.Tracks r p n d) : ∃ origin, key r p n = some origin ∧ origin.read t = some d := by
  obtain ⟨x,hx,dx⟩ := site.positive
  obtain ⟨y,hy,dy⟩ := site.negative
  obtain ⟨b,row,pos,mark,rows⟩ := agrees ct pre dx (SocketCausality.feasible_of_extract hx)
  obtain ⟨col,neg,cols⟩ := agrees ct pre dy (SocketCausality.feasible_of_extract hy)
  exact ⟨⟨b,row,col⟩,by simp [key,hx,hy,pos,neg],by simp [Key.read,mark,rows,cols]⟩

/-- Compare different APP/LAPP placements and unrelated schedules, solely
    by the source names and ordered copy choices of the two endpoints. -/
theorem across (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (pre' : Steps (RefStep o') k' (refInit B t) v)
    (left : DynamicBinderMeeting.Tracks r p n d) (right : DynamicBinderMeeting.Tracks v a b e)
    (same : key r p n = key v a b) :
    d = e ∧ ∀ {moves other s u}, FiniteSourceHistory.run (FiniteSourceHistory.initial t) moves = some s →
      d.Exposed s → FiniteSourceHistory.run (FiniteSourceHistory.initial t) other = some u →
      e.Exposed u → d.cell s = e.cell u := by
  obtain ⟨x,hx,dx⟩ := recovered ct pre left
  obtain ⟨y,hy,dy⟩ := recovered ct pre' right
  obtain rfl := Option.some.inj (hx.symm.trans (same.trans hy))
  obtain rfl := Option.some.inj (dx.symm.trans dy)
  refine ⟨rfl,?_⟩
  intro moves other s u ls es lu eu
  funext i j
  rw [DynamicBinderContact.cells (FiniteSourceHistory.reach_of_run ls) es,
    DynamicBinderContact.cells (FiniteSourceHistory.reach_of_run lu) eu]

/-- Once both endpoint roles are checked and their projected keys agree,
    every source script and every finite search budget transfers. -/
theorem queries (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (pre' : Steps (RefStep o') k' (refInit B t) v)
    (left : (DynamicBinderMeeting.locate r p n).isSome = true)
    (right : (DynamicBinderMeeting.locate v a b).isSome = true)
    (same : key r p n = key v a b) :
    DynamicBinderMeeting.query r p n = DynamicBinderMeeting.query v a b ∧
    DynamicBinderSearch.search r p n = DynamicBinderSearch.search v a b := by
  obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp left
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp right
  obtain rfl := (across ct pre pre' (DynamicBinderMeeting.locate_iff.mp hd)
    (DynamicBinderMeeting.locate_iff.mp he) same).1
  constructor <;> funext x <;> simp only [DynamicBinderMeeting.query,DynamicBinderSearch.search,hd,he,
    RefState.source_of_steps ct pre,RefState.source_of_steps ct pre']

end S8S10.PortOrigin.DynamicBinderKey
