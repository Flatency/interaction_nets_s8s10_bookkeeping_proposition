import S8S10.SecondMeetingRuns
import S8S10.WaitingFanCoverage

namespace S8S10.PortOrigin.NextMeetingDecision

open GroupedRequestMachine (Record Node erase machine implementation)
open GroupedReferenceProjection (Framed)
open FirstCommSeed (raw state)
open SecondMeetingBinding (Site)
open SoleFanAncestry (separate)

theorem initial_waiting (alt : Bool) (s : Site) :
    WaitingFanCoverage.Waiting (raw alt) (s.pos alt) (s.neg alt) := by
  apply GroupedReferenceProjection.lift_active
  rw [FirstCommSeed.erase_raw]
  exact (SecondMeetingBinding.immediate alt s).active

theorem start_wf (alt : Bool) :
    (raw alt).WellFormed (cellSignature Record Empty) [.neg] := by
  apply WaitingFanCoverage.framed_wf (FirstCommSeed.physical alt)
  exact implementation.initialWF _ _ ((no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel))

theorem lookup (edge : Framed g f h) :
    ∃ (a b : Node) (patch : Patch Record Empty),
      ActiveAt (cellSignature Record Empty) g f.positiveId f.negativeId a b ∧
      machine.rule a b = some patch ∧ patch.commit = some f.action := by
  cases edge with
  | @fire c u a site pair fired commit =>
    obtain ⟨patch,rule,eq⟩ := Option.bind_eq_some_iff.mp fired
    cases eq
    exact ⟨site.a,site.b,patch,pair,rule,commit⟩

theorem labels (wf : g.WellFormed (cellSignature Record Empty) [.neg])
    (l : ActiveAt (cellSignature Record Empty) g i j a b)
    (r : ActiveAt (cellSignature Record Empty) g i j a' b') : a = a' ∧ b = b' := by
  rcases l.eq_or_disjoint wf r with ⟨_,_,left,right⟩ | apart
  · exact ⟨left,right⟩
  · exact (apart.1 rfl).elim

theorem delayedRule (alt : Bool) (s : Site) (delay : Schedule.Trace Framed fs (raw alt) h)
    (off : separate fs = true) :
    ∃ (x y : Record) (patch : Patch Record Empty),
      ActiveAt (cellSignature Record Empty) h (s.pos alt) (s.neg alt) (.core .dupPos x) (.core .dupNeg y) ∧
      machine.rule (.core .dupPos x) (.core .dupNeg y) = some patch ∧
      patch.commit = some (actionOf .dupPos .dupNeg true) := by
  obtain ⟨x,y,initial⟩ := initial_waiting alt s
  obtain ⟨a,b,k,old,rule,commit⟩ := lookup (SecondMeetingRuns.selected alt false s)
  change ActiveAt (cellSignature Record Empty) (raw alt) (s.pos alt) (s.neg alt) a b at old
  obtain ⟨left,right⟩ := labels (start_wf alt) old initial
  rw [left,right] at rule
  exact ⟨x,y,k,WaitingFanCoverage.records_along delay off (start_wf alt) initial,rule,commit⟩

/-- The physical rule remains enabled on the original two principal ports
    through any finite number of intervening non-fan interactions. -/
theorem exists_ann (alt : Bool) (s : Site) (delay : Schedule.Trace Framed fs (raw alt) h)
    (off : separate fs = true) :
    ∃ u, Framed h ⟨erase h,s.pos alt,s.neg alt,actionOf .dupPos .dupNeg true⟩ u := by
  obtain ⟨x,y,k,pair,rule,commit⟩ := delayedRule alt s delay off
  let site : GroupedReferenceProjection.Site := ⟨s.pos alt,s.neg alt,.core .dupPos x,.core .dupNeg y⟩
  exact ⟨contract (cellSignature Record Empty) h site.i site.j site.a site.b k.rhs,
    Framed.fire (s := site) (c := ⟨k.commit,managerCount k.rhs⟩) pair
    (by simp [GroupedReferenceProjection.Site.fire,site,rule]) commit⟩

theorem only_ann (alt : Bool) (s : Site) (delay : Schedule.Trace Framed fs (raw alt) h)
    (off : separate fs = true) (event : Framed h f u)
    (pos : f.positiveId = s.pos alt) (neg : f.negativeId = s.neg alt) :
    f.action = actionOf .dupPos .dupNeg true := by
  obtain ⟨x,y,k,pair,rule,commit⟩ := delayedRule alt s delay off
  obtain ⟨a,b,m,atSite,hit,paid⟩ := lookup event
  rw [pos,neg] at atSite
  obtain ⟨left,right⟩ := labels (WaitingFanCoverage.framed_wf delay (start_wf alt)) atSite pair
  rw [left,right,rule] at hit
  cases Option.some.inj hit
  exact Option.some.inj (paid.symm.trans commit)

/-- Independently evaluate source occurrences and native producer histories
    at the actual endpoint of the physical prefix. -/
theorem source_iff (alt : Bool) (s : Site) (delay : Schedule.Trace Framed fs (raw alt) h)
    (off : separate fs = true) (seen : s.Seen moves) (choice : Bool) :
    PreservesBinding (BindingChoice.binding
      (s.probe moves ⟨erase h,fs.reverse ++ (state alt).past⟩ (s.pos alt) (s.neg alt))) choice ↔ choice = true := by
  have path := FirstCommPhysicalPrefixes.native delay off (fun _ _ _ => true) (state alt).past
  rw [FirstCommSeed.erase_raw] at path
  exact SecondMeetingBinding.requires_ann alt s path off seen choice

end S8S10.PortOrigin.NextMeetingDecision
