import S8S10.SoleFanPhysical

namespace S8S10.PortOrigin.BeforeFirstMeeting

open GroupedRequestMachine (Record Node erase init seed decorate)
open GroupedRequestOrigins (Label Route route spread localNewborn)
open SoleFanAncestry (ancestor Fan separate)
open GroupedReferenceProjection (Framed)
open SourceForkRequests (Request toPhysical)

/-- A history before the first COMM may already contain arbitrarily many
    annihilations of two fan principals. -/
def noComm (past : List Frame) : Bool := past.all fun f => f.action.pairing != some false

theorem noComm_of_separate (off : separate fs = true) : noComm fs = true := by
  unfold separate at off
  apply List.all_eq_true.mpr
  intro f mem
  have none := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp off f mem)
  simp [none]

/-- Before the first COMM, every newborn fan is a front. Look for
    the birth in the actual frames, so later reuse of a number is harmless. -/
def front : List Frame → Nat → Bool
  | [],_ => false
  | f :: past,n => if n < f.before.nextId then front past n else true

def source? (A : Placement) (t : Term) (past : List Frame) (n : Nat) : Option (Request × Bool) :=
  (ancestor past n).bind fun i => (SourceForkRequests.lookup A t i).map fun q => (q,front past n)

def Represents (isFront : Bool) (q : Request) (r : Record) : Prop :=
  if isFront then ∃ anchor, r = some (.front (toPhysical q) anchor)
  else r = some (.fork (toPhysical q))

theorem stored (rep : Represents flag q r) : r.bind Label.request = some (toPhysical q) := by
  cases flag with
  | false =>
    change r = _ at rep
    simp [rep,Label.request]
  | true =>
    obtain ⟨anchor,rfl⟩ := rep
    rfl

private def ordered : Route → Bool
  | .front _ ⟨false,true⟩ => true
  | _ => false

private def frontRoute (a b : Tag) (rhs : Net Tag) (s : Nat) : Bool :=
  let left := a == .dupPos
  a != .eraPos && b != .eraNeg && (left || b == .dupNeg) &&
    (route rhs left (if left then b else a) s).any ordered

set_option maxRecDepth 8192 in
private theorem table (a b : Tag) (bit : Bool) :
    (nativeRhs bit a b).all fun rhs => rhs.nodes.all fun (slot,t) =>
      a == .dupPos && b == .dupNeg || !(t == .dupPos || t == .dupNeg) || frontRoute a b rhs slot := by
  cases a <;> cases b <;> cases bit <;> decide +kernel

private theorem spread_front {r : Record} (hit : (route rhs left obj slot).any ordered)
    (moving : r.bind Label.request = some q) (object : Record) :
    ∃ anchor, ((r.bind Label.request).bind (fun p => spread rhs left obj p object slot)) =
      some (.front q anchor) := by
  obtain ⟨how,eq,good⟩ := (Option.any_eq_true _ _).mp hit
  cases how with
  | copy => contradiction
  | front aux bs =>
    obtain ⟨x,y⟩ := bs
    cases x <;> cases y <;> try contradiction
    simp only [moving,Option.bind_some,spread,eq]
    exact ⟨_,rfl⟩

/-- Native RHS traversal checks both auxiliary slots, so each child group
    retains its complete list of uses in the original order. -/
theorem newborn_front (patch : nativeRhs bit a b = some rhs) (mem : (slot,t) ∈ rhs.nodes) (fan : Fan t)
    (apart : ¬ (a = .dupPos ∧ b = .dupNeg)) :
    (a = .dupPos ∨ b = .dupNeg) ∧
    (∀ {q}, (if a = .dupPos then p else n).bind Label.request = some q →
      ∃ anchor, localNewborn a b p n rhs slot = some (.front q anchor)) := by
  have check := table a b bit
  rw [patch] at check
  have spec := List.all_eq_true.mp check (slot,t) mem
  have notBoth : (a == .dupPos && b == .dupNeg) = false := by
    cases ha : (a == .dupPos) <;> cases hb : (b == .dupNeg) <;> simp_all
  have isFan : (t == .dupPos || t == .dupNeg) = true := by simpa [Fan] using fan
  simp only [notBoth,isFan,Bool.not_true,Bool.false_or,frontRoute,Bool.and_eq_true,bne_iff_ne,
    Bool.or_eq_true,beq_iff_eq] at spec
  obtain ⟨⟨⟨pa,nb⟩,either⟩,routed⟩ := spec
  refine ⟨either,?_⟩
  intro q moving
  by_cases yes : a = .dupPos
  · subst a
    simpa [localNewborn,nb,moving] using spread_front (left := true) (obj := b)
      (rhs := rhs) (slot := slot) (by simpa using routed) moving n
  · obtain rfl := either.resolve_left yes
    simp only [if_neg yes] at moving
    have no := beq_eq_false_iff_ne.mpr yes
    simpa [localNewborn,pa,no,moving] using spread_front (left := false) (obj := a)
      (rhs := rhs) (slot := slot) (by simpa [no,yes] using routed) moving p

theorem newborn (patch : nativeRhs bit a b = some rhs) (mem : (slot,t) ∈ rhs.nodes) (fan : Fan t)
    (apart : ¬ (a = .dupPos ∧ b = .dupNeg)) :
    (a = .dupPos ∨ b = .dupNeg) ∧
    (∀ {q}, (if a = .dupPos then p else n).bind Label.request = some (toPhysical q) →
      Represents true q (localNewborn a b p n rhs slot)) := by
  obtain ⟨either,birth⟩ := newborn_front (p := p) (n := n) patch mem fan apart
  exact ⟨either, fun moving => birth moving⟩

private def Tracks (A : Placement) (t : Term) (past : List Frame) (g : Net Node) : Prop :=
  ∀ n tag r, (n,.core tag r) ∈ g.nodes → Fan tag →
    ∃ q, source? A t past n = some (q,front past n) ∧ Represents (front past n) q r

private theorem initial (A : Placement) (t : Term) : Tracks A t [] (init A t) := by
  intro n tag rec live fan
  obtain ⟨⟨j,a⟩,mem,eq⟩ := List.mem_map.mp live
  cases eq
  rcases fan with rfl | rfl
  · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos A t n mem)
  · obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp ((SourceForkRequests.domain A t n).mpr mem)
    exact ⟨q,by simp [source?,ancestor,found],
      by simp [front,Represents,seed,SourceForkRequests.physical_request,found]⟩

private theorem survivor (prior : Tracks A t past g) (live : (out,.core tag rec) ∈ g.nodes)
    (fan : Fan tag) (ni : out ≠ i) (nj : out ≠ j) (action : Action) :
    let history := ⟨erase g,i,j,action⟩ :: past
    ∃ q, source? A t history out = some (q,front history out) ∧ Represents (front history out) q rec := by
  simpa [source?,ancestor,front,GroupedReferenceProjection.erase_next,Net.lt_nextId_of_mem live,ni,nj]
    using prior out tag rec live fan

private theorem transfer_patch (active : ActiveAt (cellSignature Record Empty) g i j (.core a p) (.core b n))
    (patch : nativeRhs bit a b = some rhs) (prior : Tracks A t past g)
    (apart : ¬ (a = .dupPos ∧ b = .dupNeg)) :
    Tracks A t (⟨erase g,i,j,actionOf a b bit⟩ :: past)
      (contract (cellSignature Record Empty) g i j (.core a p) (.core b n)
        (decorate rhs (fun slot _ => localNewborn a b p n rhs slot))) := by
  intro out tag rec live fan
  change (out,.core tag rec) ∈ g.nodes.filter _ ++ (rhs.nodes.map _).map _ at live
  rcases List.mem_append.mp live with kept | born
  · obtain ⟨mem,outside⟩ := List.mem_filter.mp kept
    change (out != i && out != j) = true at outside
    obtain ⟨ni,nj⟩ := Bool.and_eq_true_iff.mp outside
    exact survivor prior mem fan (bne_iff_ne.mp ni) (bne_iff_ne.mp nj) _
  · rw [List.map_map] at born
    obtain ⟨⟨slot,u⟩,mem,eq⟩ := List.mem_map.mp born
    cases eq
    have fresh : ¬ g.nextId + slot < g.nextId := by omega
    obtain ⟨side,inherits⟩ := newborn (p := p) (n := n) patch mem fan apart
    by_cases left : a = .dupPos
    · have right : b ≠ .dupNeg := fun h => apart ⟨left,h⟩
      obtain ⟨q,hit,rep⟩ := prior i a p active.2.1 (.inl left)
      obtain ⟨anc,ancEq,h⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨q',src,h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact ⟨q,by simp [source?,ancestor,front,GroupedReferenceProjection.erase_next,actionOf,left,right,fresh,ancEq,src],
        by simpa [front,GroupedReferenceProjection.erase_next,fresh] using inherits (by simpa [left] using stored rep)⟩
    · have right := side.resolve_left left
      obtain ⟨q,hit,rep⟩ := prior j b n active.2.2.1 (.inr right)
      obtain ⟨anc,ancEq,h⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨q',src,h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact ⟨q,by simp [source?,ancestor,front,GroupedReferenceProjection.erase_next,actionOf,left,right,fresh,ancEq,src],
        by simpa [front,GroupedReferenceProjection.erase_next,fresh] using inherits (by simpa [left] using stored rep)⟩

private theorem transfer (edge : Framed g f h) (off : (f.action.pairing != some false) = true)
    (prior : Tracks A t past g) : Tracks A t (f :: past) h := by
  cases edge with
  | @fire c u action site live fired commit =>
    obtain ⟨i,j,pa,nb⟩ := site
    cases pa with
    | manager _ m => exact nomatch m
    | core a p =>
      cases nb with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain ⟨k,rule,eq⟩ := Option.bind_eq_some_iff.mp fired
        cases eq
        obtain ⟨d,_,rest⟩ := Option.bind_eq_some_iff.mp rule
        obtain ⟨rhs,native,eq⟩ := Option.bind_eq_some_iff.mp rest
        cases eq
        cases Option.some.inj commit
        by_cases fans : a = .dupPos ∧ b = .dupNeg
        · obtain ⟨rfl,rfl⟩ := fans
          have ann : d = true := by cases d <;> first | rfl | contradiction
          subst d
          have empty : rhs.nodes = [] := by
            have check : (nativeRhs true .dupPos .dupNeg).map Net.nodes = some [] := by decide +kernel
            simpa only [native,Option.map_some,Option.some.injEq] using check
          intro out tag rec resident fan
          change (out,.core tag rec) ∈ g.nodes.filter _ ++ (rhs.nodes.map _).map _ at resident
          simp only [empty,List.map_nil,List.append_nil,List.mem_filter] at resident
          obtain ⟨mem,good⟩ := resident
          change (out != i && out != j) = true at good
          obtain ⟨ni,nj⟩ := Bool.and_eq_true_iff.mp good
          exact survivor prior mem fan (bne_iff_ne.mp ni) (bne_iff_ne.mp nj) _
        · exact transfer_patch live native prior fans

private theorem along (run : Schedule.Trace Framed fs g h) (single : noComm fs = true)
    (prior : Tracks A t past g) : Tracks A t (fs.reverse ++ past) h := by
  induction run generalizing past with
  | nil => exact prior
  | cons edge _ ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp single
    simpa using ih rest (transfer edge one prior)

theorem agrees_before_comm (run : Schedule.Trace Framed fs (init A t) g) (off : noComm fs.reverse = true)
    (live : (n,.core tag rec) ∈ g.nodes) (fan : Fan tag) :
    ∃ q, source? A t fs.reverse n = some (q,front fs.reverse n) ∧ Represents (front fs.reverse n) q rec := by
  have single : noComm fs = true := by simpa [noComm] using off
  exact (by simpa using along run single (initial A t) : Tracks A t fs.reverse g) n tag rec live fan

theorem agrees (run : Schedule.Trace Framed fs (init A t) g) (sep : separate fs.reverse = true)
    (live : (n,.core tag rec) ∈ g.nodes) (fan : Fan tag) :
    ∃ q, source? A t fs.reverse n = some (q,front fs.reverse n) ∧ Represents (front fs.reverse n) q rec :=
  agrees_before_comm run (noComm_of_separate sep) live fan

end S8S10.PortOrigin.BeforeFirstMeeting
