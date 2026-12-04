import S8S10.LineageSourceHistory
import S8S10.LineageSquare
import S8S10.NativeResidualRequests

namespace S8S10.PortOrigin.LineageLexicalRoots

open Lineage (Label Request)
open ResidualRequests (Descriptor)
open SoleFanAncestry (Fan)

private def requestKey (q : Request) := (q.binder.origin,q.uses.second)
private def labelKey (l : Option Label) := (l.bind Label.request).map requestKey
private def baseKey (d : Descriptor) := (d.base.owner,d.base.cut)

private theorem copied_base (outer inner : Descriptor) (side : Bool) :
    baseKey (outer.copied inner side) = baseKey inner := by
  unfold Descriptor.copied
  split <;> rfl

private theorem fan_slot (patch : nativeRhs bit a b = some rhs)
    (mem : (slot,t) ∈ rhs.nodes) (fan : Fan t) :
    slot < 4 ∧ ((nativeRhs bit a b).getD default).nodes.any (fun nt =>
      nt.1 == slot && (nt.2 == .dupPos || nt.2 == .dupNeg)) = true := by
  have small : (nativeRhs bit a b).all (fun p => p.nodes.all fun nt => nt.1 < 4) = true := by
    cases a <;> cases b <;> cases bit <;> decide +kernel
  rw [patch] at small ⊢
  refine ⟨of_decide_eq_true (List.all_eq_true.mp small _ mem),List.any_eq_true.mpr ⟨_,mem,?_⟩⟩
  rcases fan with rfl | rfl <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem spread_key (patch : nativeRhs bit a b = some rhs)
    (mem : (slot,t) ∈ rhs.nodes) (fan : Fan t) (q : Request) (data : Option Label) :
    labelKey (Lineage.spreadLabel rhs (a == .dupPos) (if a == .dupPos then b else a) q data slot) =
      if a = .dupPos ∧ b = .dupNeg ∧ slot < 2 then labelKey data else some (requestKey q) := by
  obtain ⟨bound,hit⟩ := fan_slot patch mem fan
  have eq : rhs = (nativeRhs bit a b).getD default := by simp [patch]
  rw [eq]
  clear eq mem patch rhs fan t
  cases a <;> cases b <;> cases bit <;>
    rcases (show slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 by omega) with rfl|rfl|rfl|rfl <;>
    first | contradiction | rfl | (cases data with | none => rfl | some lab => cases lab <;> rfl)

private theorem fan_no_erase (patch : nativeRhs bit a b = some rhs)
    (mem : (slot,t) ∈ rhs.nodes) (fan : Fan t) : a ≠ .eraPos ∧ b ≠ .eraNeg := by
  have table : (nativeRhs bit a b).all fun p => p.nodes.all fun (_,t) =>
      !(t == .dupPos || t == .dupNeg) || (!(a == .eraPos) && !(b == .eraNeg)) := by
    cases a <;> cases b <;> cases bit <;> decide +kernel
  rw [patch] at table
  have result := List.all_eq_true.mp table _ mem
  rcases fan with rfl|rfl <;> simpa using result

private theorem moving_request {id : Nat} {book : Lineage.Labels}
    (root : labelKey (book.lookup id) = some key) :
    ∃ q, (book.lookup id).bind Label.request = some q ∧ requestKey q = key :=
  Option.map_eq_some_iff.mp root

private def Tracks (I : Lineage.Input) (base : Nat → Option SourceForkRequests.Request)
    (r : RefState) : Prop :=
  ∀ id tag, (id,tag) ∈ r.net.nodes → Fan tag →
    ∃ d, ResidualRequests.history base r.past id = some d ∧
      labelKey ((Lineage.history I r.past).lookup id) = some (baseKey d)

private theorem step (edge : RefFire o r f u) (support : Lineage.Supported I r)
    (old : Tracks I base r) : Tracks I base u := by
  cases edge with
  | @fire i j a b rhs active patch =>
    let f := frameOf o r i j a b
    have fire := RefFire.fire active patch (oracle := o)
    have selected : nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative =
        some rhs := (Lineage.actual_patch a b _).trans patch
    intro id tag live fan
    change (id,tag) ∈ r.net.nodes.filter _ ++ rhs.nodes.map _ at live
    rcases List.mem_append.mp live with kept|fresh
    · obtain ⟨mem,away⟩ := List.mem_filter.mp kept
      change (id != i && id != j) = true at away
      simp only [Bool.and_eq_true,bne_iff_ne] at away
      obtain ⟨d,hd,root⟩ := old id tag mem fan
      exact ⟨d,by simpa [ResidualRequests.history,ResidualRequests.advance,frameOf,
        Net.lt_nextId_of_mem mem,away.1,away.2] using hd,
        by rwa [Lineage.history_after_other fire mem away.1 away.2]⟩
    · obtain ⟨⟨slot,tag⟩,mem,eq⟩ := List.mem_map.mp fresh
      cases eq
      have above : ¬ r.net.nextId + slot < r.net.nextId := by omega
      have birth := Lineage.Square.birth_lookup fire support selected mem
      change (Lineage.history I _).lookup (r.net.nextId + slot) = _ at birth
      obtain ⟨ha,hb⟩ := fan_no_erase patch mem fan
      have side := NativeResidualRequests.fan_parent patch mem fan
      by_cases left : a = .dupPos
      · subst a
        obtain ⟨p,hp,rp⟩ := old i _ active.2.1 (.inl rfl)
        obtain ⟨q,hq,kq⟩ := moving_request rp
        have key := spread_key patch mem fan q ((Lineage.history I r.past).lookup j)
        have bornKey : labelKey ((Lineage.history I (f :: r.past)).lookup (r.net.nextId + slot)) =
            (if b = .dupNeg ∧ slot < 2 then labelKey ((Lineage.history I r.past).lookup j)
             else some (baseKey p)) := by
          rw [birth]
          simpa [Lineage.newborn,f,frameOf,actionOf,hb,hq,kq] using key
        by_cases right : b = .dupNeg
        · subst b
          obtain ⟨n,hn,rn⟩ := old j _ active.2.2.1 (.inr rfl)
          cases bit : o r i j with
          | true =>
            rw [bit] at patch
            cases Option.some.inj patch
            contradiction
          | false =>
            rw [bit] at patch
            have bound := (fan_slot patch mem fan).1
            rcases (show slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 by omega) with rfl|rfl|rfl|rfl
            all_goals refine ⟨_,by simp [ResidualRequests.history,ResidualRequests.advance,
              frameOf,actionOf,above,bit,hp,hn,ResidualRequests.born] <;> rfl,?_⟩
            all_goals simpa [rn,copied_base] using bornKey
        · exact ⟨p.asFront,by simp [ResidualRequests.history,ResidualRequests.advance,frameOf,
            actionOf,above,right,hp],by simpa [right] using bornKey⟩
      · obtain rfl := side.resolve_left left
        obtain ⟨n,hn,rn⟩ := old j _ active.2.2.1 (.inr rfl)
        obtain ⟨q,hq,kq⟩ := moving_request rn
        refine ⟨n.asFront,by simp [ResidualRequests.history,ResidualRequests.advance,frameOf,
          actionOf,above,left,hn],?_⟩
        rw [birth]
        simpa [Lineage.newborn,f,frameOf,actionOf,ha,left,hq,kq] using
          spread_key patch mem fan q ((Lineage.history I r.past).lookup i)

private theorem along (path : Schedule.Steps (RefStep o) k s r) :
    Lineage.Supported I s → Tracks I base s → Tracks I base r := by
  induction path with
  | nil => exact fun _ h => h
  | cons first _ ih =>
    obtain ⟨_,fire⟩ := first
    exact fun sup h => ih (Lineage.supported_step sup fire) (step fire sup h)

private abbrev seed := SourceForkRequests.lookup RepeatedTrace.placement RepeatedSource.source

private theorem initial : Tracks RepeatedEveryPrefix.sourceInput seed RepeatedTrace.initial := by
  intro id tag live fan
  have ids : ∀ nt ∈ RepeatedTrace.initial.net.nodes,
      (nt.2 == .dupPos || nt.2 == .dupNeg) = true → nt.1 = 10 ∨ nt.1 = 15 := by decide +kernel
  have casesId := ids (id,tag) live (by rcases fan with rfl|rfl <;> rfl)
  rcases casesId with rfl|rfl
  · exact ⟨Descriptor.initial ((seed 10).getD ⟨[],[],[],[]⟩),by decide +kernel,by decide +kernel⟩
  · exact ⟨Descriptor.initial ((seed 15).getD ⟨[],[],[],[]⟩),by decide +kernel,by decide +kernel⟩

/-- Every live fan, including a waiting one, has both a source request and
    a residual descriptor. They identify the same binder and binary cut. -/
theorem repeated_live {id : Nat} (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (live : (id,tag) ∈ r.net.nodes) (fan : Fan tag) :
    ∃ lab q d, (Lineage.history RepeatedEveryPrefix.sourceInput r.past).lookup id = some lab ∧
      lab.request = some q ∧ ResidualRequests.requestAt r id = some d ∧
      d.base.owner = q.binder.origin ∧ d.base.cut = q.uses.second := by
  have closed : RepeatedSource.source.Closed :=
    (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
  obtain ⟨d,hd,hk⟩ := along pre (Lineage.supported_initial _) initial id tag live fan
  obtain ⟨q,hq,eq⟩ := moving_request hk
  obtain ⟨lab,hit,req⟩ := Option.bind_eq_some_iff.mp hq
  rw [NativeResidualRequests.requestAt_history closed (A := RepeatedTrace.placement) pre]
  exact ⟨lab,q,d,hit,req,hd,(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩

/-- Given the source request read at the fan, recover its lexical root from
    the independent residual history on the same native prefix. -/
theorem repeated {id : Nat} {lab : Label} {q : Request}
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (live : (id,tag) ∈ r.net.nodes) (fan : Fan tag)
    (hit : (Lineage.history RepeatedEveryPrefix.sourceInput r.past).lookup id = some lab)
    (req : lab.request = some q) :
    ∃ d, ResidualRequests.requestAt r id = some d ∧ d.base.owner = q.binder.origin ∧
      d.base.cut = q.uses.second := by
  obtain ⟨label,request,d,hl,hr,rest⟩ := repeated_live pre live fan
  obtain rfl := Option.some.inj (hl.symm.trans hit)
  obtain rfl := Option.some.inj (hr.symm.trans req)
  exact ⟨d,rest⟩

end S8S10.PortOrigin.LineageLexicalRoots
