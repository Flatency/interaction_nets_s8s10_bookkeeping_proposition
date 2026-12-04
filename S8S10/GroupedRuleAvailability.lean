import S8S10.ReachableLabels
import S8S10.GroupedInitialFanDomain
import S8S10.GroupedFanBirthDomain

namespace S8S10.PortOrigin.GroupedRuleAvailability

open GroupedRequestOrigins (Label decision)
open GroupedFanBirthDomain (HasRequest)
open GroupedRequestMachine (Node machine implementation)

private def labelled : Node → Prop
  | .core a r => HasRequest a r
  | .manager _ m => nomatch m

private theorem initial (A : Placement) (t : Term) :
    (implementation.initial A t).AllLabels labelled := by
  rintro i (⟨a,r⟩ | ⟨_,m⟩) live
  · exact GroupedInitialFanDomain.init_fan_request live
  · exact nomatch m

private theorem births (a b : Node) (patch : S8S10.Patch GroupedRequestMachine.Record Empty)
    (hp : labelled a) (hn : labelled b) (choice : machine.rule a b = some patch) :
    patch.rhs.AllLabels labelled := by
  cases a with
  | manager _ m => exact nomatch m
  | core a p =>
    cases b with
    | manager _ m => exact nomatch m
    | core b n =>
      rintro i (⟨t,r⟩ | ⟨_,m⟩) born
      · exact GroupedFanBirthDomain.patch_hasRequest hp hn choice born
      · exact nomatch m

private theorem decision_present (hp : HasRequest a p) (hn : HasRequest b n) :
    ∃ bit, decision a b p n = some bit := by
  by_cases fans : a = .dupPos ∧ b = .dupNeg
  · rcases fans with ⟨rfl,rfl⟩
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (hp (.inl rfl))
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (hn (.inr rfl))
    simp [decision,hx,hy]
  · simp [decision,fans]

/-- Every active pair on every reachable presentation has a rule. Request
    availability says nothing about which source bindings its decision preserves. -/
theorem enabled_total : EnabledTotal implementation := by
  apply enabled_of_label_invariant labelled (fun A t _ => initial A t) births
  rintro (⟨a,p⟩ | ⟨_,m⟩) (⟨b,n⟩ | ⟨_,k⟩) hp hn pos neg <;>
    first | exact nomatch m | exact nomatch k | skip
  obtain ⟨d,selected⟩ := decision_present hp hn
  obtain ⟨rhs,found⟩ := Option.isSome_iff_exists.mp (nativeRhs_total a b pos neg d)
  simp [implementation,machine,GroupedRequestMachine.rule,selected,found]

theorem terminal_iff_no_pair (g : Live implementation) :
    Schedule.Terminal (RunStep implementation) g ↔ ∀ raw, graphOf raw = g.val →
      NoActivePair (cellSignature GroupedRequestMachine.Record Empty) raw :=
  terminal_iff_clear enabled_total g

end S8S10.PortOrigin.GroupedRuleAvailability
