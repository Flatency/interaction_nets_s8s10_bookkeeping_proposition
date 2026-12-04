import S8S10.CopyChain
import S8S10.HistoryOracleFirst

namespace S8S10.PortOrigin.CopyChainExchange

open RepeatedEveryPrefix (sourceInput)
open RepeatedRecognition (callKey)
open Lineage.Orders (Site)
open HistoryOracle (VerifiedStep VerifiedFire)

/-- A pending second duplication. Its negative principal is traced back to
    the selected COMM output while the positive principal still carries I. -/
structure Ready (r : RefState) (x : Site) (i : Bool) : Prop where
  lam : x.a = .lam
  dup : x.b = .dupNeg
  active : ActiveAt nativeSignature r.net x.p x.n x.a x.b
  fork : CopyChain.forkFrom r.past x.n i = true
  actual : (Lineage.history sourceInput r.past).lookup x.p = some (.syntax (callKey i).object)

abbrev after (x : Site) (r : RefState) := x.after sourceInput r
abbrev frame (x : Site) (r : RefState) := x.frame sourceInput r

private theorem Ready.site (h : Ready r x i) : x.Ready sourceInput r :=
  ⟨h.active,fun fan => by have := fan.1; simp [h.lam] at this⟩

theorem Ready.verified (h : Ready r x i) : VerifiedFire r (frame x r) (after x r) := by
  refine ⟨⟨_,x.fire h.site⟩,?_⟩
  intro c bit
  simp [frame,Site.frame,frameOf,actionOf,h.lam] at bit

private theorem birth (h : Ready r x i) :
    CopyChain.Chain (after x r) (r.net.nextId+2) (r.net.nextId+3) i := by
  have born : RepeatedRecognition.atBirth (frame x r) (r.net.nextId+2) (r.net.nextId+3) :=
    RepeatedRecognition.atBirth_layout.mpr ⟨h.lam,h.dup,rfl,rfl⟩
  change CopyChain.detect (frame x r :: r.past) _ _ _ = true
  rw [CopyChain.detect, if_pos born]
  simp [frame, Site.frame, frameOf, h.actual, h.fork]

private theorem waiting (hx : Ready r x i) (hy : Ready r y k) (apart : DisjointPair y.p y.n x.p x.n) :
    Ready (after y r) x i := by
  have kept : CopyChain.Kept (frame y r) x.n := ⟨hx.dup ▸ hx.active.2.2.1, apart.2.2.1,apart.2.2.2⟩
  refine ⟨hx.lam,hx.dup,hx.active.after_disjoint apart,?_,?_⟩
  · change CopyChain.forkFrom (frame y r :: r.past) x.n i = true
    rw [CopyChain.forkFrom,if_pos kept,hx.fork]
  · exact (Lineage.history_after_other (y.fire hy.site) hx.active.2.1 apart.1 apart.2.1).trans hx.actual

private theorem resident (h : Ready r x i) :
    (r.net.nextId+2,Tag.dupPos) ∈ (after x r).net.nodes ∧
    (r.net.nextId+3,Tag.dupNeg) ∈ (after x r).net.nodes := by
  have mem (slot : Nat) (tag : Tag) (localMem : (slot,tag) ∈ (x.rhs sourceInput r).nodes) :
      (r.net.nextId+slot,tag) ∈ (after x r).net.nodes :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(slot,tag),localMem,rfl⟩)
  constructor <;> apply mem <;> unfold Site.rhs <;> rw [h.lam,h.dup] <;>
    cases Lineage.oracle sourceInput r x.p x.n <;> decide

private theorem chain_waits (hx : Ready r x i) (hy : Ready r y k) :
    CopyChain.Chain (after y (after x r)) (r.net.nextId+2) (r.net.nextId+3) i := by
  obtain ⟨p,n⟩ := resident hx
  have liveP := hy.active.2.1
  have liveN := hy.active.2.2.1
  let f := frame y (after x r)
  have kept : RepeatedRecognition.survived f (r.net.nextId+2) (r.net.nextId+3) :=
    ⟨p,n,(r.net.fresh_disjoint liveP 2).symm,(r.net.fresh_disjoint liveN 2).symm,
      (r.net.fresh_disjoint liveP 3).symm,(r.net.fresh_disjoint liveN 3).symm⟩
  have older (h : RepeatedRecognition.atBirth f (r.net.nextId+2) (r.net.nextId+3)) : False :=
    f.before.fresh_disjoint p 2 (RepeatedRecognition.atBirth_layout.mp h).2.2.1
  change CopyChain.detect (f :: (after x r).past) _ _ _ = true
  rw [CopyChain.detect,if_neg older,if_pos kept]
  exact birth hx

/-- Both schedules fire the two specified spreads. For x the allocator base
    is taken immediately before x fires in each schedule. No endpoint match,
    equality of histories, or semantic answer is assumed. -/
theorem swap (hx : Ready r x i) (hy : Ready r y k) (apart : DisjointPair x.p x.n y.p y.n) :
    Schedule.Trace VerifiedFire [frame x r, frame y (after x r)] r (after y (after x r)) ∧
    Schedule.Trace VerifiedFire [frame y r, frame x (after y r)] r (after x (after y r)) ∧
    CopyChain.Chain (after y (after x r)) (r.net.nextId+2) (r.net.nextId+3) i ∧
    CopyChain.Chain (after x (after y r)) ((after y r).net.nextId+2) ((after y r).net.nextId+3) i := by
  have reverse : DisjointPair y.p y.n x.p x.n :=
    ⟨apart.1.symm,apart.2.2.1.symm,apart.2.1.symm,apart.2.2.2.symm⟩
  have x' := waiting hx hy reverse
  exact ⟨.cons hx.verified (.cons (waiting hy hx apart).verified .nil),
    .cons hy.verified (.cons x'.verified .nil),chain_waits hx hy,birth x'⟩

private theorem extend_two (pre : Schedule.Steps VerifiedStep n a r)
    (path : Schedule.Trace VerifiedFire [f,g] r t) :
    Schedule.Steps VerifiedStep (n+2) a t := by
  cases path with
  | cons first tail => cases tail with
    | cons second done => cases done; exact (pre.snoc ⟨_,first⟩).snoc ⟨_,second⟩

private theorem reference_prefix (pre : Schedule.Steps VerifiedStep m RepeatedTrace.initial r)
    (path : Schedule.Trace VerifiedFire [f,g] r t) :
    Schedule.Steps (RefStep (HistoryOracle.extend (fun _ _ _ => false))) (m+2) RepeatedTrace.initial t :=
  HistoryOracle.replay_verified (extend_two pre path) (fun _ _ _ => false)

/-- Equality of both full port records, including their dynamic request
    histories, before erasing marks to lexical addresses. -/
theorem swap_ports (pre : Schedule.Steps VerifiedStep m RepeatedTrace.initial r)
    (hx : Ready r x i) (hy : Ready r y k) (apart : DisjointPair x.p x.n y.p y.n) (j : Bool) :
    let xy := after y (after x r)
    let yx := after x (after y r)
    let base := (after y r).net.nextId
    Lineage.atPort sourceInput ⟨xy⟩ (r.net.nextId+2) j = Lineage.atPort sourceInput ⟨yx⟩ (base+2) j ∧
    Lineage.atPort sourceInput ⟨xy⟩ (r.net.nextId+3) j = Lineage.atPort sourceInput ⟨yx⟩ (base+3) j := by
  obtain ⟨xy,yx,left,right⟩ := swap hx hy apart
  have hp := CopyChain.ports (reference_prefix pre xy) left j
  have hq := CopyChain.ports (reference_prefix pre yx) right j
  exact ⟨hp.1.trans hq.1.symm,hp.2.trans hq.2.symm⟩

theorem swap_wires (pre : Schedule.Steps VerifiedStep m RepeatedTrace.initial r)
    (hx : Ready r x i) (hy : Ready r y k) (apart : DisjointPair x.p x.n y.p y.n)
    (seen : RepeatedHistoryMeeting.Seen moves i part)
    (seen' : RepeatedHistoryMeeting.Seen moves' i part') (j l : Bool) :
    RepeatedHistoryMeeting.probe part (after y (after x r)) (r.net.nextId+2) (r.net.nextId+3) j l =
    RepeatedHistoryMeeting.probe part' (after x (after y r)) ((after y r).net.nextId+2)
      ((after y r).net.nextId+3) j l := by
  obtain ⟨xy,yx,left,right⟩ := swap hx hy apart
  exact CopyChain.same_wires (reference_prefix pre xy) (reference_prefix pre yx) left right seen seen' j l

end S8S10.PortOrigin.CopyChainExchange
