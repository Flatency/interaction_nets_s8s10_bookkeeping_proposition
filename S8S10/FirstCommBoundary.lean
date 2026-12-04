import S8S10.SoleFanSuffix
import S8S10.BeforeFirstMeeting

namespace S8S10.PortOrigin.FirstCommBoundary

open Source (Addr)
open SourceForkRequests (Request toPhysical)
open GroupedRequestMachine (init erase Record Node decorate)
open GroupedRequestOrigins (Label localNewborn)
open GroupedReferenceProjection (Framed)
open SoleFanPhysical (recordKey)
open SoleFanAncestry (Fan separate)
open BeforeFirstMeeting (Represents)

inductive Key where
  | initial (owner cut : Addr)
  | copy (outer : Addr) (uses : List Addr) (inner cut : Addr)
  deriving Repr, DecidableEq

def encode : Key → GroupedStackOrder.Key
  | .initial a c => (.source a,c)
  | .copy a uses b c => (.copy (.source a) uses (.source b),c)

theorem encode_injective : Function.Injective encode := by
  intro a b eq
  cases a <;> cases b <;> simp_all [encode,and_assoc]

private def original (r : Request) : Key := .initial r.owner r.cut

def copiedKey (outer inner : Request) (side : Bool) : Key :=
  .copy outer.owner (if side then outer.right else outer.left) inner.owner inner.cut

/-- A row copies the negative input. An original binder fork acquires one
    generation of call history, whereas a propagated front keeps its
    enclosing request. Both column outputs carry the positive request. -/
def born (outer inner : Request) (innerFront : Bool) : Nat → Option Key
  | 0 => some (if innerFront then original inner else copiedKey outer inner false)
  | 1 => some (if innerFront then original inner else copiedKey outer inner true)
  | 2 | 3 => some (original outer)
  | _ => none

/-- The two rows of a copied fork denote disjoint, nonempty groups of dynamic
    binder occurrences, even when one branch contains several variable uses. -/
theorem distinct_copies (valid : SourceForkRequests.Truth t outer) (inner : Request) :
    copiedKey outer inner false ≠ copiedKey outer inner true := by
  intro eq
  have same : outer.left = outer.right := (Key.copy.inj eq).2.1
  obtain ⟨a,mem⟩ := List.exists_mem_of_length_pos valid.nonemptyLeft
  exact valid.separate a mem (same ▸ mem)

theorem copied_marks (outer inner : Request) (side : Bool) :
    (encode (copiedKey outer inner side)).1.marks =
      (if side then outer.right else outer.left).map (fun use =>
        Lineage.inserted ⟨use,[]⟩ ⟨inner.owner,[]⟩) := by
  have marks := GroupedRequestOrigins.through_marks_single (toPhysical outer) side
    (object := .source inner.owner) (owner := ⟨outer.owner,[]⟩) (base := ⟨inner.owner,[]⟩) rfl rfl
  cases side <;> exact marks

theorem disjoint_marks (valid : SourceForkRequests.Truth t outer) (inner : Request) :
    ∀ m ∈ (encode (copiedKey outer inner false)).1.marks,
      m ∉ (encode (copiedKey outer inner true)).1.marks := by
  simp only [copied_marks,Bool.false_eq_true,if_false,if_true,List.mem_map]
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
  have same : b = a := by simpa [Lineage.inserted] using congrArg Development.Mark.copies eq
  exact valid.separate a ha (same ▸ hb)

def seed (prior : Nat → Option (Request × Bool)) (f : Frame) (n : Nat) : Option Key :=
  if n < f.before.nextId then
    if n = f.positiveId ∨ n = f.negativeId then none else (prior n).map (original ·.1)
  else do
    let p ← prior f.positiveId
    let m ← prior f.negativeId
    born p.1 m.1 m.2 (n - f.before.nextId)

private def rhs := (nativeRhs false .dupPos .dupNeg).getD default

private theorem input_key (known : Represents front q r) :
    recordKey r = some (encode (original q)) := by
  cases front with
  | false => obtain rfl : r = _ := known; rfl
  | true => obtain ⟨a,rfl⟩ := known; rfl

private theorem birth_key {p n : Record} (hp : Represents f q p) (hn : Represents b s n)
    (mem : (slot,tag) ∈ rhs.nodes) :
    recordKey (localNewborn .dupPos .dupNeg p n rhs slot) = (born q s b slot).map encode := by
  have slots : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by
    change (slot,tag) ∈ [(0,Tag.dupNeg),(1,.dupNeg),(2,.dupPos),(3,.dupPos)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with h|h|h|h <;> simp [h.1]
  cases f with
  | false =>
    obtain rfl : p = _ := hp
    cases b with
    | false => obtain rfl : n = _ := hn; rcases slots with rfl|rfl|rfl|rfl <;> rfl
    | true => obtain ⟨a,rfl⟩ := hn; rcases slots with rfl|rfl|rfl|rfl <;> rfl
  | true =>
    obtain ⟨a,rfl⟩ := hp
    cases b with
    | false => obtain rfl : n = _ := hn; rcases slots with rfl|rfl|rfl|rfl <;> rfl
    | true => obtain ⟨a,rfl⟩ := hn; rcases slots with rfl|rfl|rfl|rfl <;> rfl

private def Describes (g : Net Node) (prior : Nat → Option (Request × Bool)) : Prop :=
  ∀ n tag rec, (n,.core tag rec) ∈ g.nodes → Fan tag →
    ∃ q b, prior n = some (q,b) ∧ Represents b q rec

private theorem at_patch (pair : ActiveAt (cellSignature Record Empty) g i j
    (.core .dupPos p) (.core .dupNeg n)) (before : Describes g prior) :
    SoleFanSuffix.SeedAgrees
      (contract (cellSignature Record Empty) g i j (.core .dupPos p) (.core .dupNeg n)
        (decorate rhs fun slot _ => localNewborn .dupPos .dupNeg p n rhs slot))
      (seed prior ⟨erase g,i,j,actionOf .dupPos .dupNeg false⟩) encode := by
  intro k tag rec live fan
  simp only [contract,decorate] at live
  rcases List.mem_append.mp live with kept | fresh
  · obtain ⟨resident,outside⟩ := List.mem_filter.mp kept
    change (k != i && k != j) = true at outside
    obtain ⟨ni,nj⟩ := Bool.and_eq_true_iff.mp outside
    obtain ⟨q,b,found,rep⟩ := before k tag rec resident fan
    simpa [seed,GroupedReferenceProjection.erase_next,Net.lt_nextId_of_mem resident,bne_iff_ne.mp ni,
      bne_iff_ne.mp nj,found] using input_key rep
  · rw [List.map_map] at fresh
    obtain ⟨⟨slot,t⟩,mem,eq⟩ := List.mem_map.mp fresh
    cases eq
    obtain ⟨outer,f,pos,hp⟩ := before i _ p pair.2.1 (.inl rfl)
    obtain ⟨inner,b,neg,hn⟩ := before j _ n pair.2.2.1 (.inr rfl)
    have above : ¬g.nextId+slot < g.nextId := by omega
    simpa [seed,GroupedReferenceProjection.erase_next,above,pos,neg] using birth_key hp hn mem

private theorem at_frame (step : Framed g f h) (comm : f.action = actionOf .dupPos .dupNeg false)
    (before : Describes g prior) : SoleFanSuffix.SeedAgrees h (seed prior f) encode := by
  cases step with
  | @fire c u action site live fired commit =>
    obtain ⟨i,j,ca,cb⟩ := site
    cases ca with
    | manager _ m => exact nomatch m
    | core a p =>
      cases cb with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain ⟨patch,rule,eq⟩ := Option.bind_eq_some_iff.mp fired
        cases eq
        obtain ⟨d,_,rest⟩ := Option.bind_eq_some_iff.mp rule
        obtain ⟨patch,native,eq⟩ := Option.bind_eq_some_iff.mp rest
        cases eq
        cases Option.some.inj commit
        change actionOf a b d = actionOf .dupPos .dupNeg false at comm
        obtain rfl : a = .dupPos := congrArg Action.positive comm
        obtain rfl : b = .dupNeg := congrArg Action.negative comm
        obtain rfl : d = false := Option.some.inj (congrArg Action.pairing comm)
        have eq : patch = rhs := (Option.some.inj native).symm
        subst patch
        exact at_patch live before

/-- Alignment at the boundary follows from the compiled source, the off-fan
    prefix and the actual selected COMM. It is unnecessary to assume that
    any physical request key equals the source key. -/
theorem seed_agrees (pre : Schedule.Trace Framed fs (init A t) g) (sep : separate fs.reverse = true)
    (step : Framed g f h) (comm : f.action = actionOf .dupPos .dupNeg false) :
    SoleFanSuffix.SeedAgrees h (seed (BeforeFirstMeeting.source? A t fs.reverse) f) encode := by
  apply at_frame step comm
  intro n tag rec live fan
  obtain ⟨q,found,rep⟩ := BeforeFirstMeeting.agrees pre sep live fan
  exact ⟨q,_,found,rep⟩

/-- Earlier annihilations consume both inputs and create no fan. Their
    presence in the physical prefix therefore also permits the same seed. -/
theorem seed_agrees_before_comm (pre : Schedule.Trace Framed fs (init A t) g)
    (off : BeforeFirstMeeting.noComm fs.reverse = true)
    (step : Framed g f h) (comm : f.action = actionOf .dupPos .dupNeg false) :
    SoleFanSuffix.SeedAgrees h (seed (BeforeFirstMeeting.source? A t fs.reverse) f) encode := by
  apply at_frame step comm
  intro n tag rec live fan
  obtain ⟨q,found,rep⟩ := BeforeFirstMeeting.agrees_before_comm pre off live fan
  exact ⟨q,_,found,rep⟩

end S8S10.PortOrigin.FirstCommBoundary
