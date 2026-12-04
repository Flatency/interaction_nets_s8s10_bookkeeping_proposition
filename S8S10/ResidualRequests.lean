import S8S10.SourceForkRequests
import S8S10.SourcePlacementRecovery

namespace S8S10.PortOrigin.ResidualRequests

open GroupedRequestOrigins (History)
open SourceForkRequests (Request Truth)
open Development (Mark)

/-- The original lexical cut stays attached to an occurrence while
    substitutions distinguish dynamic copies of its binder. -/
structure Descriptor where
  base : Request
  owner : History
  front : Bool
  deriving DecidableEq, Repr

def Descriptor.physical (d : Descriptor) : GroupedRequestOrigins.Request :=
  ⟨d.owner,d.base.cut,⟨d.base.left,d.base.right⟩⟩

def Descriptor.initial (q : Request) : Descriptor := ⟨q,.source q.owner,false⟩
def Descriptor.asFront (d : Descriptor) := {d with front := true}

def Descriptor.group (d : Descriptor) (side : Bool) :=
  (Branches.mk d.base.left d.base.right).get side

def Descriptor.objectBase (outer inner : Descriptor) :=
  History.intervalBase outer.owner (outer.base.left ++ outer.base.right) inner.owner

def Descriptor.copied (outer inner : Descriptor) (side : Bool) : Descriptor :=
  if inner.front then inner else
    {inner with owner := .copy outer.owner (outer.group side) (outer.objectBase inner)}

def born (outer inner : Descriptor) : Nat → Option Descriptor
  | 0 => some (outer.copied inner false)
  | 1 => some (outer.copied inner true)
  | 2 | 3 => some outer.asFront
  | _ => none

/-- Indexed by a live output fan. The COMM grid has two rows and two
    columns; ordinary spreads transmit their sole incoming request. -/
def advance (prior : Nat → Option Descriptor) (f : Frame) (out : Nat) : Option Descriptor :=
  if out < f.before.nextId then
    if out = f.positiveId ∨ out = f.negativeId then none else prior out
  else match f.action.pairing with
    | some true => none
    | some false => do
      let p ← prior f.positiveId
      let n ← prior f.negativeId
      born p n (out - f.before.nextId)
    | none =>
      if f.action.positive = .dupPos then (prior f.positiveId).map Descriptor.asFront
      else if f.action.negative = .dupNeg then (prior f.negativeId).map Descriptor.asFront
      else none

def history (base : Nat → Option Request) : List Frame → Nat → Option Descriptor
  | [] => fun n => (base n).map Descriptor.initial
  | f :: past => advance (history base past) f

def requestAt (r : RefState) : Nat → Option Descriptor :=
  history (fun i => (SourcePlacementRecovery.fork? r i).bind SourceForkRequests.fromOrigin) r.past

def keyAt (r : RefState) (n : Nat) : Option (History × Source.Addr) :=
  (requestAt r n).map fun d => (d.owner,d.base.cut)

/-- A structural candidate, to be tested against independent source binding
    observations. Its arguments are two native principals and their history. -/
def compareRequests (r : RefState) (i j : Nat) : Bool :=
  match keyAt r i, keyAt r j with
  | some x,some y => x == y
  | _,_ => false

/-- Copies in the same grouped history have equally many substitution
    addresses. This locates a new use even if both existing histories
    contain more than one occurrence. -/
def depth : History → Nat
  | .source _ => 0
  | .copy owner _ object => depth owner + 1 + depth object

theorem mem_copy (owner object : History) (sites : List Source.Addr) (m : Mark) :
    m ∈ (History.copy owner sites object).marks ↔
    ∃ o ∈ owner.marks, ∃ s ∈ sites, ∃ b ∈ object.marks, Lineage.inserted ⟨s,o.copies⟩ b = m := by
  change m ∈ (owner.marks.flatMap fun o => sites.flatMap fun s =>
    object.marks.map (Lineage.inserted ⟨s,o.copies⟩)) ↔ _
  simp only [List.mem_flatMap,List.mem_map]

theorem copies_length {owner : History} (m : Mark) (live : m ∈ owner.marks) :
    m.copies.length = depth owner := by
  induction owner generalizing m with
  | source p => simp [History.marks] at live; simp [live,depth]
  | copy o sites b ho hb =>
    obtain ⟨a,ha,_,_,x,hx,rfl⟩ := (mem_copy ..).mp live
    simp [Lineage.inserted,depth,ho a ha,hb x hx]
    omega

def InhabitedHistory : History → Prop
  | .source _ => True
  | .copy o sites b => InhabitedHistory o ∧ 0 < sites.length ∧ InhabitedHistory b

theorem exists_mark {h : History} (valid : InhabitedHistory h) : ∃ m, m ∈ h.marks := by
  induction h with
  | source p => exact ⟨⟨p,[]⟩,by simp [History.marks]⟩
  | copy o sites b ho hb =>
    obtain ⟨m,hm⟩ := ho valid.1
    obtain ⟨s,hs⟩ := List.exists_mem_of_length_pos valid.2.1
    obtain ⟨n,hn⟩ := hb valid.2.2
    exact ⟨_,(mem_copy ..).mpr ⟨m,hm,s,hs,n,hn,rfl⟩⟩

private theorem copyBase_inhabited (q : GroupedRequestOrigins.Request) {h : History} (ok : InhabitedHistory h) :
    InhabitedHistory (q.copyBase h) := by
  cases h with
  | source => exact ok
  | copy o sites b =>
    change InhabitedHistory (if o == q.owner && sites == q.segment then b else .copy o sites b)
    split
    · exact ok.2.2
    · exact ok

def originalBinder : History → Source.Addr
  | .source p => p
  | .copy _ _ object => originalBinder object

theorem mark_origin (owner : History) (m : Mark) (h : m ∈ owner.marks) :
    m.origin = originalBinder owner := by
  induction owner generalizing m with
  | source p => simpa [History.marks] using congrArg Mark.origin (List.mem_singleton.mp h)
  | copy o sites b _ ih =>
    obtain ⟨_,_,_,_,x,hx,rfl⟩ := (mem_copy ..).mp h
    exact ih x hx

/-- Check the lexical binder of every insertion address in the history,
    including substitutions in the owner of an enclosing request. -/
def Scoped (t : Term) : History → Prop
  | .source _ => True
  | .copy o sites b => Scoped t o ∧ Scoped t b ∧
    ∀ s ∈ sites, Source.binderAt t s = some (originalBinder o)

private theorem copyBase_origin (q : GroupedRequestOrigins.Request) (h : History) :
    originalBinder (q.copyBase h) = originalBinder h := by
  cases h with
  | source => rfl
  | copy o sites b =>
    change originalBinder (if o == q.owner && sites == q.segment then b else .copy o sites b) = _
    split <;> rfl

private theorem copyBase_scoped (q : GroupedRequestOrigins.Request) {h : History} (ok : Scoped t h) :
    Scoped t (q.copyBase h) := by
  cases h with
  | source => exact ok
  | copy o sites b =>
    change Scoped t (if o == q.owner && sites == q.segment then b else .copy o sites b)
    split
    · exact ok.2.1
    · exact ok

structure Valid (t : Term) (d : Descriptor) : Prop where
  lexical : Truth t d.base
  inhabited : InhabitedHistory d.owner
  origin : originalBinder d.owner = d.base.owner
  wellScoped : Scoped t d.owner

private theorem Valid.asFront (ok : Valid t d) : Valid t d.asFront :=
  ⟨ok.lexical,ok.inhabited,ok.origin,ok.wellScoped⟩

private theorem through_valid (left : Valid t outer) (right : Valid t inner) (side : Bool) :
    InhabitedHistory (outer.physical.through side inner.owner) := by
  refine ⟨left.inhabited,?_,copyBase_inhabited _ right.inhabited⟩
  cases side
  · exact left.lexical.nonemptyLeft
  · exact left.lexical.nonemptyRight

theorem copied_valid (left : Valid t outer) (right : Valid t inner) (side : Bool) :
    Valid t (outer.copied inner side) := by
  unfold Descriptor.copied
  split
  · exact right
  · refine ⟨right.lexical,through_valid left right side,(copyBase_origin outer.physical inner.owner).trans right.origin,
      left.wellScoped,copyBase_scoped outer.physical right.wellScoped,?_⟩
    intro use h
    change Source.binderAt t use = some (originalBinder outer.owner)
    rw [left.origin]
    apply left.lexical.lexical
    cases side
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ h

private theorem born_valid (left : Valid t outer) (right : Valid t inner) (hit : born outer inner slot = some d) :
    Valid t d := by
  unfold born at hit
  split at hit <;> cases hit
  · exact copied_valid left right false
  · exact copied_valid left right true
  all_goals exact left.asFront

private theorem advance_valid (invariant : ∀ n e, prior n = some e → Valid t e)
    (hit : advance prior f out = some d) : Valid t d := by
  unfold advance at hit
  split at hit
  · split at hit
    · contradiction
    · exact invariant _ _ hit
  · split at hit
    · contradiction
    · obtain ⟨outer,hp,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨inner,hn,birth⟩ := Option.bind_eq_some_iff.mp rest
      exact born_valid (invariant _ _ hp) (invariant _ _ hn) birth
    · split at hit
      · obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp hit
        cases eq
        exact (invariant _ _ hv).asFront
      · split at hit
        · obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp hit
          cases eq
          exact (invariant _ _ hv).asFront
        · contradiction

theorem history_valid (initialTruth : ∀ i q, base i = some q → Truth t q)
    (hit : history base past n = some d) : Valid t d := by
  induction past generalizing n d with
  | nil =>
    obtain ⟨q,hq,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact ⟨initialTruth _ _ hq,trivial,rfl,trivial⟩
  | cons f past ih => exact advance_valid (fun _ _ h => ih h) hit

theorem requestAt_valid (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (found : requestAt r n = some d) : Valid t d := by
  apply history_valid _ found
  intro i q h
  rw [SourcePlacementRecovery.fork_of_steps closed pre] at h
  exact SourceForkRequests.truth h

/-- The selecting use occupies the same position in every mark of a group,
    even when both the calling context and the copied object have histories. -/
theorem inserted_use (a : Mark) (live : a ∈ parent.marks) (p : Source.Addr) (z : Mark) :
    (Lineage.inserted ⟨p,a.copies⟩ z).copies[depth parent]? = some p := by
  rw [← copies_length _ live]
  simp [Lineage.inserted,List.append_assoc]

theorem disjoint_marks {outer : Descriptor} (left : Truth t outer.base) (inner : Descriptor) :
    ∀ m ∈ (outer.physical.through false inner.owner).marks,
      m ∉ (outer.physical.through true inner.owner).marks := by
  intro m hl hr
  obtain ⟨o,ho,s,hs,b,_,rfl⟩ := (mem_copy ..).mp hl
  obtain ⟨o',ho',s',hs',b',_,eq⟩ := (mem_copy ..).mp hr
  have same := congrArg (fun (z : Mark) => z.copies[depth outer.owner]?) eq
  have point := (inserted_use (parent := outer.owner) o' ho' s' b').symm.trans
    (same.trans (inserted_use (parent := outer.owner) o ho s b))
  exact left.separate s hs ((Option.some.inj point) ▸ hs')

/-- Both dynamic rows of a freshly copied original fork are populated
    and have disjoint binder occurrences, at arbitrary history depth. -/
theorem copied_rows (left : Valid t outer) (right : Valid t inner) (fork : inner.front = false) :
    (∀ side, ∃ m, m ∈ (outer.copied inner side).owner.marks) ∧
    ∀ m ∈ (outer.copied inner false).owner.marks, m ∉ (outer.copied inner true).owner.marks := by
  exact ⟨fun side => exists_mark (copied_valid left right side).inhabited,
    by simpa [Descriptor.copied,fork] using disjoint_marks left.lexical inner⟩

end S8S10.PortOrigin.ResidualRequests
