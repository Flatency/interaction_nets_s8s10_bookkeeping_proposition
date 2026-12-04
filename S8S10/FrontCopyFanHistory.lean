import S8S10.FrontCopyReplay
import S8S10.NativeResidualRequests
import S8S10.ResidualCommPatch
import S8S10.SoleFanSuffix

namespace S8S10.PortOrigin.FrontCopyFanHistory

open ResidualRequests (Descriptor)
open GroupedRequestMachine (Record)
open GroupedRequestOrigins (Label)
open ResidualCommPatch (Represents stored)
open SoleFanAncestry (Fan)
open FrontCopyMachine (newborn)

/-- Both binder forks and travelling fronts acquire a substitution when
    copied. Branch groups and the enclosing interval come from source uses. -/
def copied (outer inner : Descriptor) (side : Bool) : Descriptor :=
  {inner with owner := .copy outer.owner (outer.group side) (outer.objectBase inner)}

def born (outer inner : Descriptor) : Nat → Option Descriptor
  | 0 => some (copied outer inner false)
  | 1 => some (copied outer inner true)
  | 2 | 3 => some outer.asFront
  | _ => none

/-- Query a surviving fan or follow the fan principals that produced it.
    This uses allocation boundaries, principal IDs and the interaction kind.
    No syntax cell or lambda anchor is replayed. -/
def advance (prior : Nat → Option Descriptor) (f : Frame) (id : Nat) : Option Descriptor :=
  if id < f.before.nextId then
    if id = f.positiveId ∨ id = f.negativeId then none else prior id
  else match f.action.pairing with
    | some true => none
    | some false => do
      let p ← prior f.positiveId
      let n ← prior f.negativeId
      born p n (id - f.before.nextId)
    | none =>
      if f.action.positive = .dupPos then (prior f.positiveId).map Descriptor.asFront
      else if f.action.negative = .dupNeg then (prior f.negativeId).map Descriptor.asFront
      else none

def history (base : Nat → Option SourceForkRequests.Request) : List Frame → Nat → Option Descriptor
  | [] => fun id => (base id).map Descriptor.initial
  | f :: prior => advance (history base prior) f

def requestAt (r : RefState) : Nat → Option Descriptor :=
  history (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) r.past

def keyAt (r : RefState) (id : Nat) : Option GroupedStackOrder.Key :=
  (requestAt r id).map fun d => (d.owner,d.base.cut)

def compareRequests (r : RefState) (i j : Nat) : Bool :=
  match keyAt r i,keyAt r j with
  | some p,some n => p == n
  | _,_ => false

private def grid := (nativeRhs false .dupPos .dupNeg).getD default

private theorem rep_cases (known : Represents d rec) :
    rec = some (.fork d.physical) ∨ ∃ a, rec = some (.front d.physical a) := by
  unfold Represents at known
  split at known
  · exact .inr known
  · exact .inl known

theorem newborn_comm (outer inner : Descriptor) (hp : Represents outer p) (hn : Represents inner n)
    (patch : nativeRhs false .dupPos .dupNeg = some rhs) (mem : (slot,t) ∈ rhs.nodes) :
    ∃ d, born outer inner slot = some d ∧ Represents d (newborn .dupPos .dupNeg p n rhs slot) := by
  have eq : rhs = grid := (Option.some.inj patch).symm
  subst rhs
  change (slot,t) ∈ [(0,Tag.dupNeg),(1,.dupNeg),(2,.dupPos),(3,.dupPos)] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  have slots : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by
    rcases mem with h|h|h|h <;> simp [h.1]
  obtain ⟨_,_,role⟩ := inner
  cases role with
  | false =>
    obtain rfl : n = some _ := hn
    rcases rep_cases hp with rfl|⟨_,rfl⟩ <;> rcases slots with rfl|rfl|rfl|rfl <;> refine ⟨_,rfl,?_⟩
    all_goals first | rfl | exact ⟨none,rfl⟩
  | true =>
    obtain ⟨anchor,rfl⟩ := hn
    rcases rep_cases hp with rfl|⟨_,rfl⟩ <;> rcases slots with rfl|rfl|rfl|rfl <;> refine ⟨_,rfl,?_⟩
    all_goals first | exact ⟨anchor,rfl⟩ | exact ⟨none,rfl⟩

private theorem ordinary (off : ¬ (a = .dupPos ∧ b = .dupNeg)) :
    newborn a b p n rhs k = GroupedRequestOrigins.localNewborn a b p n rhs k := by
  unfold newborn
  split <;> simp_all

private theorem record_birth (patch : nativeRhs (o r i j) a b = some rhs)
    (labels : FrontCopyReplay.Labels) (slot : Nat) (t : Tag) :
    FrontCopyReplay.advance labels (frameOf o r i j a b) (r.net.nextId + slot) t =
      newborn a b (labels i a) (labels j b) rhs slot := by
  have above : ¬ r.net.nextId + slot < r.net.nextId := by omega
  simp only [FrontCopyReplay.advance,frameOf,if_neg above]
  change ((nativeRhs ((actionOf a b (o r i j)).pairing.getD false) a b).bind _) = _
  rw [Lineage.actual_patch,patch]
  simp [actionOf]

private def Tracks (A : Placement) (t : Term) (r : RefState) : Prop :=
  ∀ id a, (id,a) ∈ r.net.nodes → Fan a →
    ∃ d, history (SourceForkRequests.lookup A t) r.past id = some d ∧
      Represents d (FrontCopyReplay.history (GroupedRequestMachine.seed A t) r.past id a)

private theorem initial (A : Placement) (t : Term) : Tracks A t (refInit A t) := by
  intro i a live fan
  rcases fan with rfl|rfl
  · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos A t i live)
  · obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp ((SourceForkRequests.domain A t i).mpr live)
    exact ⟨.initial q,by simp [history,refInit,found],by
      simp [Represents,FrontCopyReplay.history,refInit,Descriptor.initial,Descriptor.physical,
        GroupedRequestMachine.seed,SourceForkRequests.physical_request,found,SourceForkRequests.toPhysical]⟩

private theorem step (edge : RefFire o r f u) (old : Tracks A t r) : Tracks A t u := by
  cases edge with
  | @fire i j a b rhs active patch =>
    intro id tag live fan
    change (id,tag) ∈ r.net.nodes.filter _ ++ rhs.nodes.map _ at live
    rcases List.mem_append.mp live with kept|fresh
    · obtain ⟨mem,away⟩ := List.mem_filter.mp kept
      change (id != i && id != j) = true at away
      simp only [Bool.and_eq_true,bne_iff_ne] at away
      simpa [history,FrontCopyReplay.history,advance,FrontCopyReplay.advance,frameOf,
        Net.lt_nextId_of_mem mem,away.1,away.2] using old id tag mem fan
    · obtain ⟨⟨slot,tag⟩,mem,eq⟩ := List.mem_map.mp fresh
      cases eq
      have above : ¬ r.net.nextId + slot < r.net.nextId := by omega
      simp only [history,FrontCopyReplay.history,record_birth patch]
      by_cases both : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := both
        cases bit : o r i j with
        | true =>
          rw [bit] at patch
          cases Option.some.inj patch
          contradiction
        | false =>
          obtain ⟨outer,hp,rp⟩ := old i _ active.2.1 (.inl rfl)
          obtain ⟨inner,hn,rn⟩ := old j _ active.2.2.1 (.inr rfl)
          obtain ⟨d,hit,rep⟩ := newborn_comm outer inner rp rn (bit ▸ patch) mem
          exact ⟨d,by simpa [advance,frameOf,actionOf,above,bit,hp,hn] using hit,rep⟩
      · rw [ordinary both]
        have side := NativeResidualRequests.fan_parent patch mem fan
        by_cases left : a = .dupPos
        · have right : b ≠ .dupNeg := fun h => both ⟨left,h⟩
          obtain ⟨d,hp,rp⟩ := old i a active.2.1 (.inl left)
          refine ⟨d.asFront,by simp [advance,frameOf,actionOf,above,left,right,hp],?_⟩
          exact ResidualCommPatch.newborn_sole d patch mem fan both (by simpa [left] using stored rp)
        · have right := side.resolve_left left
          obtain ⟨d,hn,rn⟩ := old j b active.2.2.1 (.inr right)
          refine ⟨d.asFront,by simp [advance,frameOf,actionOf,above,left,right,hn],?_⟩
          exact ResidualCommPatch.newborn_sole d patch mem fan both (by simpa [left] using stored rn)

/-- Even a prefix produced by a different native oracle can be inspected.
    Only the actual recorded choices are replayed in the source history. -/
theorem represents (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (mem : (i,a) ∈ r.net.nodes) (fan : Fan a) :
    ∃ d, requestAt r i = some d ∧ Represents d (FrontCopyReplay.records r i a) := by
  have go {s u n} (path : Schedule.Steps (RefStep o) n s u) : Tracks A t s → Tracks A t u := by
    induction path with
    | nil => exact id
    | cons e _ ih => exact fun old => ih (step e.choose_spec old)
  have base : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t := by
    funext id
    rw [SourcePlacementRecovery.fork_of_steps closed pre]
    rfl
  simpa only [requestAt,base,FrontCopyReplay.records,FrontCopySeed.seed_of_steps closed pre]
    using go pre (initial A t) i a mem fan

theorem compare_eq (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (active : ActiveAt nativeSignature r.net i j .dupPos .dupNeg) :
    compareRequests r i j = FrontCopyReplay.oracle r i j := by
  obtain ⟨p,hp,rp⟩ := represents closed pre active.2.1 (.inl rfl)
  obtain ⟨n,hn,rn⟩ := represents closed pre active.2.2.1 (.inr rfl)
  simp [compareRequests,keyAt,hp,hn,FrontCopyReplay.oracle,GroupedRequestOrigins.decision,stored rp,stored rn,
    Descriptor.physical]
  rfl

theorem queried (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (look : RootRequestAgreement.Queried r.net i) :
    GroupedStackOrder.keyAt (FrontCopyReplay.decode r) i = keyAt r i := by
  obtain ⟨a,live,fan⟩ := SoleFanSuffix.queried look
  obtain ⟨d,found,rep⟩ := represents closed pre live fan
  have member : (i,.core a (FrontCopyReplay.records r i a)) ∈ (FrontCopyReplay.decode r).nodes :=
    List.mem_map.mpr ⟨_,live,rfl⟩
  have wf := reference_wellFormed pre (compileRoot_wellFormed A t closed)
  have decWF : (FrontCopyReplay.decode r).WellFormed (cellSignature Record Empty) [.neg] := by
    change (GroupedRequestMachine.decorate r.net _).wellFormedB _ _ = true
    rw [GroupedRequestMachine.decorate_wellFormed]
    exact wf
  rw [SoleFanPhysical.key_eq_record (ReachableNodeIds.of_wellFormed decWF) member]
  simp [keyAt,found,SoleFanPhysical.recordKey,stored rep,Descriptor.physical]

end S8S10.PortOrigin.FrontCopyFanHistory
