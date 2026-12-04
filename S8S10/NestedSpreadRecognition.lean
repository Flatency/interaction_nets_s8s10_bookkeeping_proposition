import S8S10.NestedSpreadAncestry
import S8S10.CompiledForkCells
import S8S10.IdentityForkRecognition

namespace S8S10.PortOrigin.NestedSpreadRecognition

open Source (Addr subtermAt)
open Compiler.CompiledForks (Origin rootLookup)
open NestedSpreadAncestry (Keeps)
open Schedule (Trace Steps)

private structure Birth where
  newer : List Frame
  frame : Frame
  older : List Frame

/-- Walk backwards until the allocation boundary. Stop if this handle
    was consumed: a later reuse must not lead into an older lifetime. -/
private def birth (id slot : Nat) : List Frame → Option Birth
  | [] => none
  | f :: fs =>
    if id < f.before.nextId then
      if id = f.positiveId ∨ id = f.negativeId then none
      else (birth id slot fs).map fun b => {b with newer := f :: b.newer}
    else if id = f.before.nextId + slot then some ⟨[],f,fs⟩ else none

private theorem birth_split (hit : birth id' slot fs = some b) : fs = b.newer ++ b.frame :: b.older := by
  induction fs generalizing b with
  | nil => cases hit
  | cons f fs ih =>
    simp only [birth] at hit
    split at hit
    · split at hit
      · contradiction
      · obtain ⟨b',older,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact congrArg (f :: ·) (ih older)
    · split at hit <;> cases hit; rfl

structure Span where
  before : List Frame
  first : Frame
  between : List Frame
  second : Frame
  later : List Frame

def Span.frames (s : Span) := s.before ++ s.first :: (s.between ++ s.second :: s.later)

private def producers (p n : Nat) (past : List Frame) : Option Span := do
  let g ← birth n 3 past
  let f ← birth p 2 g.older
  return ⟨f.older.reverse,f.frame,f.newer.reverse,g.frame,g.newer.reverse⟩

private theorem frames_of_producers (found : producers p n past = some s) : past.reverse = s.frames := by
  obtain ⟨g,gb,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨f,fb,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  rw [birth_split gb,birth_split fb]
  simp [Span.frames,List.reverse_append,List.append_assoc]

private instance (i : Nat) (fs : List Frame) : Decidable (Keeps i fs) := by unfold Keeps; infer_instance

/-- Both objects and the initial fork must survive up to their respective
    uses. The inner copy is driven by slot 3 of the outer lambda spread. -/
structure Layout (s : Span) (p n : Nat) : Prop where
  lam₁ : s.first.action.positive = .lam
  fan₁ : s.first.action.negative = .dupNeg
  lam₂ : s.second.action.positive = .lam
  fan₂ : s.second.action.negative = .dupNeg
  moving : s.second.negativeId = s.first.before.nextId + 3
  pos : p = s.first.before.nextId + 2
  neg : n = s.second.before.nextId + 3
  outer : Keeps s.first.positiveId s.before
  fork : Keeps s.first.negativeId s.before
  inner : Keeps s.second.positiveId (s.before ++ s.first :: s.between)
  transit : Keeps (s.first.before.nextId+3) s.between
  binder : Keeps (s.first.before.nextId+2) (s.between ++ s.second :: s.later)
  body : Keeps (s.second.before.nextId+3) s.later

private instance (s : Span) (p n : Nat) : Decidable (Layout s p n) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩,
      fun x => ⟨x.lam₁,x.fan₁,x.lam₂,x.fan₂,x.moving,x.pos,x.neg,x.outer,x.fork,x.inner,x.transit,x.binder,x.body⟩⟩

def projection : Term := .lam (.lam (.var 1))

structure Site where
  span : Span
  cut : Addr
  fork : Origin

private def inspect (r : RefState) (p n : Nat) (s : Span) : Option Site := do
  let t ← r.source?
  let d ← SourcePlacementRecovery.fork? r s.first.negativeId
  let locations := syntaxLocations r.initialNet [] (.port 0 0) t
  let obj ← locations.lookup (.lambda s.first.positiveId)
  let cut := obj.dropLast
  if Layout s p n ∧ obj = cut ++ [.arg] ∧ locations.lookup (.lambda s.second.positiveId) = some (obj ++ [.body]) ∧
      d.owner = cut ++ [.fn] ∧ subtermAt t cut = some (.app (.lam d.body) projection) ∧
      r.initialNet.HasWire (.port s.first.positiveId 1) (.port s.second.positiveId 2) then
    some ⟨s,cut,d⟩
  else none

/-- The caller supplies current principals. All producer frames, the source
    redex and the binder split are recovered without consulting a fan oracle. -/
def locate (r : RefState) (p n : Nat) := (producers p n r.past).bind (inspect r p n)

structure Anchored (A : Placement) (t : Term) (m : Site) (p n : Nat) : Prop where
  layout : Layout m.span p n
  fork : rootLookup A t m.span.first.negativeId = some m.fork
  owner : m.fork.owner = m.cut ++ [.fn]
  redex : subtermAt t m.cut = some (.app (.lam m.fork.body) projection)
  outer : (syntaxLocations (compileRoot A t) [] (.port 0 0) t).lookup (.lambda m.span.first.positiveId) =
    some (m.cut ++ [.arg])
  inner : (syntaxLocations (compileRoot A t) [] (.port 0 0) t).lookup (.lambda m.span.second.positiveId) =
    some ((m.cut ++ [.arg]) ++ [.body])
  wire : (compileRoot A t).HasWire (.port m.span.first.positiveId 1) (.port m.span.second.positiveId 2)

theorem located (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m) :
    Anchored A t m p n ∧ ∃ x u y v, Trace (RefFire o) m.span.before (refInit A t) x ∧
      RefFire o x m.span.first u ∧ Trace (RefFire o) m.span.between u y ∧ RefFire o y m.span.second v ∧
      Trace (RefFire o) m.span.later v r := by
  obtain ⟨s,inHist,found⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨fs,path,_⟩ := pre.labels
  have hist : r.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace path
  have eq := frames_of_producers inHist
  rw [hist,List.reverse_reverse] at eq
  rw [eq] at path
  obtain ⟨x,u,prefixRun,first,rest⟩ := IdentityForkRecognition.split_at s.before path
  obtain ⟨y,v,mid,second,tail⟩ := IdentityForkRecognition.split_at s.between rest
  simp only [inspect,RefState.source_of_steps ct pre,RefState.initialNet_of_steps pre,
    SourcePlacementRecovery.fork_of_steps ct pre] at found
  obtain ⟨_,src,found⟩ := Option.bind_eq_some_iff.mp found
  cases src
  obtain ⟨d,fork,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨obj,loc,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i ok
    cases rest
    obtain ⟨l,addr,inner,owner,redex,wired⟩ := ok
    exact ⟨⟨l,fork,owner,redex,loc.trans (congrArg some addr),inner.trans (congrArg (fun p => some (p ++ [.body])) addr),wired⟩,
      _,_,_,_,prefixRun,first,mid,second,tail⟩
  · contradiction

private theorem picked (hit : locate r p n = some m) : producers p n r.past = some m.span := by
  obtain ⟨s,h,found⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest <;> cases rest
  exact h

private theorem birth_waits (delay : Trace (RefFire o) fs r u) (live : (n,tag) ∈ r.net.nodes)
    (away : Keeps n fs) (found : birth n slot r.past = some b) :
    birth n slot u.past = some {b with newer := fs.reverse ++ b.newer} := by
  induction delay generalizing b with
  | nil => exact found
  | @cons r f mid fs u edge tail ih =>
    have apart := away f (.head _)
    have next : birth n slot mid.past = some {b with newer := f :: b.newer} := by
      cases edge
      simp only [frameOf] at apart
      simp [birth,frameOf,Net.lt_nextId_of_mem live,apart.1,apart.2,found]
    have kept : (n,tag) ∈ mid.net.nodes := by cases edge; exact contract_retains_node live apart.1 apart.2
    simpa [List.reverse_cons,List.append_assoc] using ih kept (fun e he => away e (.tail _ he)) next

def Site.delayed (s : Site) (fs : List Frame) : Site :=
  {s with span := {s.span with later := s.span.later ++ fs}}

/-- The same two producer frames and the same compiler fork are recovered
    after a disjoint delay. Other fan/fan interactions may fire in it. -/
theorem waits (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) (delay : Trace (RefFire o) fs r u)
    (live : (n,Tag.dupNeg) ∈ r.net.nodes) (pos : Keeps p fs) (neg : Keeps n fs) :
    locate u p n = some (m.delayed fs) := by
  have a := (located ct pre hit).1
  obtain ⟨g,gb,rest⟩ := Option.bind_eq_some_iff.mp (picked hit)
  obtain ⟨f,fb,eq⟩ := Option.bind_eq_some_iff.mp rest
  have prod : producers p n u.past = some (m.delayed fs).span := by
    simp [producers,birth_waits delay live neg gb,fb,Site.delayed,← Option.some.inj eq,List.reverse_append]
  obtain ⟨_,run,_⟩ := pre.labels
  have reach := (run.append delay).steps
  have l := a.layout
  have join {id' : Nat} {xs ys : List Frame} (h : Keeps id' xs) (k : Keeps id' ys) : Keeps id' (xs ++ ys) :=
    fun e mem => (List.mem_append.mp mem).elim (h e) (k e)
  have more : Layout (m.delayed fs).span p n := {l with
    binder := by simpa [Site.delayed,List.append_assoc] using join l.binder (l.pos ▸ pos)
    body := join l.body (l.neg ▸ neg)}
  simp only [locate,prod,Option.bind_some,inspect,RefState.source_of_steps ct reach,
    SourcePlacementRecovery.fork_of_steps ct reach,RefState.initialNet_of_steps reach]
  simp [Site.delayed,a.fork,a.outer,a.inner,a.owner,a.redex,a.wire]
  exact more

end S8S10.PortOrigin.NestedSpreadRecognition
