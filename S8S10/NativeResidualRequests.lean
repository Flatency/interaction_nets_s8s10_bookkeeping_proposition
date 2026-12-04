import S8S10.ResidualRequests
import S8S10.SoleFanAncestry

namespace S8S10.PortOrigin.NativeResidualRequests

open ResidualRequests (Descriptor Valid history advance born requestAt)
open SourceForkRequests (Request lookup)
open SoleFanAncestry (Fan)

private def Covered (base : Nat → Option Request) (r : RefState) : Prop :=
  ∀ n a, (n,a) ∈ r.net.nodes → Fan a →
    ∃ d, history base r.past n = some d ∧ ∃ i, base i = some d.base

private theorem copied_base (p n : Descriptor) (side : Bool) :
    (p.copied n side).base = n.base := by
  unfold Descriptor.copied
  split <;> rfl

private theorem birth_table (bit : Bool) (a b : Tag) :
    (nativeRhs bit a b).all fun rhs => rhs.nodes.all fun (_,t) =>
      !(t == .dupPos || t == .dupNeg) || (a == .dupPos || b == .dupNeg) := by
  cases a <;> cases b <;> cases bit <;> decide +kernel

theorem fan_parent (patch : nativeRhs bit a b = some rhs) (mem : (slot,t) ∈ rhs.nodes)
    (fan : Fan t) : a = .dupPos ∨ b = .dupNeg := by
  have table := birth_table bit a b
  rw [patch] at table
  have check := List.all_eq_true.mp table (slot,t) mem
  rcases fan with rfl|rfl <;> simpa using check

private theorem grid_birth (patch : nativeRhs bit .dupPos .dupNeg = some rhs)
    (mem : (slot,t) ∈ rhs.nodes) (p n : Descriptor) :
    bit = false ∧ ∃ d, born p n slot = some d ∧ (d.base = n.base ∨ d.base = p.base) := by
  cases bit with
  | true =>
    cases Option.some.inj patch
    contradiction
  | false =>
    cases Option.some.inj patch
    change (slot,t) ∈ [(0,Tag.dupNeg),(1,.dupNeg),(2,.dupPos),(3,.dupPos)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    refine ⟨rfl,?_⟩
    rcases mem with h|h|h|h <;> rw [h.1]
    · exact ⟨_,rfl,.inl (copied_base ..)⟩
    · exact ⟨_,rfl,.inl (copied_base ..)⟩
    · exact ⟨_,rfl,.inr rfl⟩
    · exact ⟨_,rfl,.inr rfl⟩

private theorem transfer (edge : RefFire o s f u) (before : Covered base s) :
    Covered base u := by
  cases edge with
  | @fire i j a b rhs active patch =>
    intro out tag live fan
    change (out,tag) ∈ s.net.nodes.filter _ ++ rhs.nodes.map _ at live
    rcases List.mem_append.mp live with kept | fresh
    · obtain ⟨mem,away⟩ := List.mem_filter.mp kept
      change (out != i && out != j) = true at away
      simp only [Bool.and_eq_true,bne_iff_ne] at away
      obtain ⟨d,hit,orig⟩ := before out tag mem fan
      exact ⟨d,by simpa [history,advance,frameOf,Net.lt_nextId_of_mem mem,away.1,away.2] using hit,orig⟩
    · obtain ⟨⟨slot,tag⟩,mem,eq⟩ := List.mem_map.mp fresh
      cases eq
      have above : ¬ s.net.nextId + slot < s.net.nextId := by omega
      by_cases both : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := both
        obtain ⟨p,hp,op⟩ := before i _ active.2.1 (.inl rfl)
        obtain ⟨n,hn,on⟩ := before j _ active.2.2.1 (.inr rfl)
        obtain ⟨bit,d,newborn,base_eq⟩ := grid_birth patch mem p n
        refine ⟨d,by simpa [history,advance,frameOf,actionOf,above,bit,hp,hn] using newborn,?_⟩
        rcases base_eq with eq|eq
        · simpa [eq] using on
        · simpa [eq] using op
      · have side := fan_parent patch mem fan
        by_cases left : a = .dupPos
        · have right : b ≠ .dupNeg := fun h => both ⟨left,h⟩
          obtain ⟨d,hit,orig⟩ := before i a active.2.1 (.inl left)
          exact ⟨d.asFront,by simp [history,advance,frameOf,actionOf,above,left,right,hit],orig⟩
        · have right := side.resolve_left left
          obtain ⟨d,hit,orig⟩ := before j b active.2.2.1 (.inr right)
          exact ⟨d.asFront,by simp [history,advance,frameOf,actionOf,above,left,right,hit],orig⟩

private theorem along (path : Schedule.Steps (RefStep o) k s r) :
    Covered base s → Covered base r := by
  induction path with
  | nil => exact id
  | cons first _ ih => exact fun before => ih (transfer first.choose_spec before)

theorem requestAt_history (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    requestAt r = history (lookup A t) r.past := by
  unfold requestAt
  congr 1
  funext i
  exact congrArg (fun x => x.bind SourceForkRequests.fromOrigin)
    (SourcePlacementRecovery.fork_of_steps closed pre i)

/-- Along every finite native run, each live fan traces to a particular
    compiler fork. The oracle may have taken either fan/fan rule at every
    preceding meeting. -/
theorem live_fan (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (live : (n,a) ∈ r.net.nodes) (fan : Fan a) :
    ∃ d, requestAt r n = some d ∧ Valid t d ∧ ∃ i, lookup A t i = some d.base := by
  have start : Covered (lookup A t) (refInit A t) := by
    intro i tag mem h
    rcases h with rfl|rfl
    · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos A t i mem)
    · obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp ((SourceForkRequests.domain A t i).mpr mem)
      exact ⟨.initial q,by simp [refInit,history,hq],i,hq⟩
  obtain ⟨d,hit,orig⟩ := along pre start n a live fan
  rw [← requestAt_history closed pre] at hit
  exact ⟨d,hit,ResidualRequests.requestAt_valid closed pre hit,orig⟩

/-- A native COMM creates two live negative rows. When the negative input
    is a fork, both rows denote nonempty, disjoint sets of binder occurrences. -/
theorem comm_rows (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (comm : f.action.pairing = some false) :
    ∃ p n, requestAt r f.positiveId = some p ∧ requestAt r f.negativeId = some n ∧
      (∀ side : Bool, let row := f.before.nextId + (if side then 1 else 0)
        (row,Tag.dupNeg) ∈ u.net.nodes ∧ requestAt u row = some (p.copied n side)) ∧
      (n.front = false →
        (∀ side, ∃ m, m ∈ (p.copied n side).owner.marks) ∧
        ∀ m ∈ (p.copied n false).owner.marks, m ∉ (p.copied n true).owner.marks) := by
  have post := pre.snoc (show RefStep o r u from ⟨f,edge⟩)
  cases edge with
  | @fire i j a b rhs active patch =>
    change (if a == .dupPos && b == .dupNeg then some (o r i j) else none) = some false at comm
    split at comm <;> try contradiction
    rename_i both
    obtain ⟨rfl,rfl⟩ := (Bool.and_eq_true_iff.mp both).imp beq_iff_eq.mp beq_iff_eq.mp
    have bit := Option.some.inj comm
    rw [bit] at patch
    obtain ⟨p,hp,vp,_⟩ := live_fan closed pre active.2.1 (.inl rfl)
    obtain ⟨n,hn,vn,_⟩ := live_fan closed pre active.2.2.1 (.inr rfl)
    refine ⟨p,n,hp,hn,?_,ResidualRequests.copied_rows vp vn⟩
    rw [requestAt_history closed pre] at hp hn
    intro side
    have rowMem : ((if side then 1 else 0),Tag.dupNeg) ∈ rhs.nodes := by
      cases Option.some.inj patch
      cases side <;> decide
    constructor
    · apply List.mem_append_right
      exact List.mem_map_of_mem rowMem
    · rw [requestAt_history closed post]
      have above : ¬ r.net.nextId + (if side then 1 else 0) < r.net.nextId := by omega
      simp only [frameOf,history,advance,above,if_false,actionOf,beq_self_eq_true,Bool.and_self,
        if_true,bit,hp,hn,Nat.add_sub_cancel_left]
      cases side <;> rfl

/-- A positive structural comparison forces a common marked binder, and
    both cut occurrences belong to the same original lambda. The converse
    would require a separate source interpretation of the entire meeting. -/
theorem ann_common_binder (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (pair : ActiveAt nativeSignature r.net i j .dupPos .dupNeg)
    (ann : ResidualRequests.compareRequests r i j = true) :
    ∃ p n, requestAt r i = some p ∧ requestAt r j = some n ∧ p.base.cut = n.base.cut ∧
      ∃ m ∈ p.owner.marks, m ∈ n.owner.marks ∧
        m.origin = p.base.owner ∧ m.origin = n.base.owner ∧
        Source.binderAt t p.base.cut = some m.origin := by
  obtain ⟨p,hp,vp,_⟩ := live_fan closed pre pair.2.1 (.inl rfl)
  obtain ⟨n,hn,vn,_⟩ := live_fan closed pre pair.2.2.1 (.inr rfl)
  have eq : (p.owner,p.base.cut) = (n.owner,n.base.cut) := by
    simpa [ResidualRequests.compareRequests,ResidualRequests.keyAt,hp,hn] using ann
  obtain ⟨owners,cuts⟩ := Prod.mk.inj eq
  obtain ⟨m,hm⟩ := ResidualRequests.exists_mark vp.inhabited
  have left := (ResidualRequests.mark_origin _ _ hm).trans vp.origin
  have hm' : m ∈ n.owner.marks := owners ▸ hm
  have right := (ResidualRequests.mark_origin _ _ hm').trans vn.origin
  refine ⟨p,n,hp,hn,cuts,m,hm,hm',left,right,?_⟩
  rw [left]
  exact vp.lexical.lexical _ (List.mem_append_right _ (List.mem_of_head? vp.lexical.cutHead))

end S8S10.PortOrigin.NativeResidualRequests
