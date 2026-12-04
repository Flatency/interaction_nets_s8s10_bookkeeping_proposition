import S8S10.NextMeetingDecision

namespace S8S10.PortOrigin.RepeatedPendingSites

open SecondMeetingBinding (Site Tracked)
open GroupedRequestMachine (Node Record machine erase)
open GroupedReferenceProjection (Framed)
open RepeatedGridPorts (traceUse)
open FirstCommSeed (raw state)

/-- Dispatch by the producers and sockets of the two surviving fans. -/
def locate (past : List Frame) (p n : Nat) : Option Site := do
  match traceUse .fork p past with
  | some b =>
    guard (traceUse .application n past == some b)
    return .grid b
  | none =>
    guard (RepeatedRecognition.birthKey past p n == some RepeatedIdentityPorts.key)
    return .outerIdentity

def oracle (moves : List Source.Addr) (fallback : Oracle) : Oracle := fun r p n =>
  ((locate r.past p n).bind fun s => BindingChoice.select (s.probe moves r p n)).getD (fallback r p n)

/-- The producer of the positive end suffices to distinguish the earlier I
    from either grid front, even when an allocator later reuses its address. -/
private def forkUse : Site → Option Bool
  | .grid b => some b
  | .outerIdentity => none

structure Pending (alt : Bool) (s : Site) (g : Net Node) (past : List Frame) : Prop where
  source : Tracked s ⟨erase g,past⟩ (s.pos alt) (s.neg alt)
  fork : traceUse .fork (s.pos alt) past = forkUse s
  enabled : ∃ (x y : Record) (patch : Patch Record Empty),
    ActiveAt (cellSignature Record Empty) g (s.pos alt) (s.neg alt) (.core .dupPos x) (.core .dupNeg y) ∧
    machine.rule (.core .dupPos x) (.core .dupNeg y) = some patch ∧
    patch.commit = some (actionOf .dupPos .dupNeg true)

theorem initial (alt : Bool) (s : Site) : Pending alt s (raw alt) (state alt).past := by
  have src := SecondMeetingBinding.immediate alt s
  refine ⟨?_,?_,NextMeetingDecision.delayedRule alt s .nil rfl⟩
  · simpa [FirstCommSeed.erase_raw] using src
  · cases s with
    | grid b => exact src.origin.1
    | outerIdentity => cases alt <;> decide +kernel

theorem Pending.located (h : Pending alt s g past) :
    locate past (s.pos alt) (s.neg alt) = some s := by
  have org := h.source.origin
  have fork := h.fork
  cases s with
  | grid b => simp [locate,fork,forkUse,org.2,guard]
  | outerIdentity => simp [locate,fork,forkUse,show _ = _ from org,guard]

theorem Pending.answer (h : Pending alt s g past) (seen : s.Seen moves) :
    oracle moves fallback ⟨erase g,past⟩ (s.pos alt) (s.neg alt) = true := by
  have cells := SecondMeetingBinding.four_cells h.source seen
  have sel := (BindingChoice.select_eq_some_iff ..).mpr
    (RepeatedEarlyMeetings.diagonal (w := fun i _ => s.expected i) cells)
  simp [oracle,h.located,sel]

theorem Pending.fire (h : Pending alt s g past) :
    ∃ u, Framed g ⟨erase g,s.pos alt,s.neg alt,actionOf .dupPos .dupNeg true⟩ u := by
  obtain ⟨x,y,k,pair,rule,commit⟩ := h.enabled
  let site : GroupedReferenceProjection.Site := ⟨s.pos alt,s.neg alt,.core .dupPos x,.core .dupNeg y⟩
  exact ⟨contract (cellSignature Record Empty) g site.i site.j site.a site.b k.rhs,
    Framed.fire (s := site) (c := ⟨k.commit,managerCount k.rhs⟩) pair
    (by simp [GroupedReferenceProjection.Site.fire,site,rule]) commit⟩

theorem Pending.patch (h : Pending alt s g past) (edge : Framed g f u)
    (wf : g.WellFormed (cellSignature Record Empty) [.neg])
    (pos : f.positiveId = s.pos alt) (neg : f.negativeId = s.neg alt) :
    f.action = actionOf .dupPos .dupNeg true := by
  obtain ⟨x,y,k,pair,rule,commit⟩ := h.enabled
  obtain ⟨a,b,m,atSite,hit,paid⟩ := NextMeetingDecision.lookup edge
  rw [pos,neg] at atSite
  obtain ⟨left,right⟩ := NextMeetingDecision.labels wf atSite pair
  rw [left,right,rule] at hit
  cases Option.some.inj hit
  exact Option.some.inj (paid.symm.trans commit)

theorem Pending.keep (h : Pending alt s g past) (edge : Framed g f u)
    (ref : RefFire o ⟨erase g,past⟩ f ⟨erase u,f :: past⟩)
    (apart : DisjointPair f.positiveId f.negativeId (s.pos alt) (s.neg alt)) :
    Pending alt s u (f :: past) := by
  refine ⟨h.source.after_disjoint ref apart,?_,?_⟩
  · have bef : f.before = erase g := by cases edge; rfl
    have kept : RepeatedGridPorts.End.kept .fork f (s.pos alt) = true := by
      simp [RepeatedGridPorts.End.kept,RepeatedGridPorts.End.tag,bef,h.source.active.2.1,apart.1,apart.2.1]
    simpa only [traceUse,kept,if_true] using h.fork
  · obtain ⟨x,y,k,pair,rule,commit⟩ := h.enabled
    refine ⟨x,y,k,?_,rule,commit⟩
    cases edge with
    | fire live hit paid =>
      obtain ⟨m,sel,eq⟩ := Option.bind_eq_some_iff.mp hit
      cases eq
      exact pair.after_disjoint apart

theorem Pending.quiet_apart (h : Pending alt s g past) (edge : Framed g f u)
    (wf : g.WellFormed (cellSignature Record Empty) [.neg]) (off : f.action.pairing = none) :
    DisjointPair f.positiveId f.negativeId (s.pos alt) (s.neg alt) := by
  obtain ⟨_,_,_,site,_,_⟩ := NextMeetingDecision.lookup edge
  obtain ⟨_,_,_,pair,_,_⟩ := h.enabled
  rcases site.eq_or_disjoint wf pair with ⟨p,n,_,_⟩ | disj
  · rw [h.patch edge wf p n] at off
    contradiction
  · exact disj

theorem apart_sites (alt : Bool) {s t : Site} (different : t ≠ s) :
    DisjointPair (s.pos alt) (s.neg alt) (t.pos alt) (t.neg alt) := by
  revert different
  cases alt <;> cases s <;> cases t <;> decide +revert

end S8S10.PortOrigin.RepeatedPendingSites
