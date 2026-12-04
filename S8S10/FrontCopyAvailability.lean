import S8S10.FrontCopyMachine
import S8S10.GroupedRuleAvailability

namespace S8S10.PortOrigin.FrontCopyAvailability

open FrontCopyMachine (implementation machine newborn)
open GroupedRequestMachine (Node Record)
open GroupedFanBirthDomain (HasRequest)
open GroupedRequestOrigins (Label decision)

/-- A copied negative front keeps a request when COMM extends its owner.
    All other births use the grouped machine's existing wiring rule. -/
theorem newborn_hasRequest (pos : HasRequest a p) (neg : HasRequest b n)
    (rule : nativeRhs d a b = some rhs) (born : (slot,t) ∈ rhs.nodes) :
    HasRequest t (newborn a b p n rhs slot) := by
  have original := GroupedFanBirthDomain.newborn_hasRequest pos neg rule born
  unfold newborn
  split
  · split
    · intro _
      rfl
    · exact original
  · exact original

private def labelled : Node → Prop
  | .core t r => HasRequest t r
  | .manager _ m => nomatch m

private theorem births (a b : Node) (patch : S8S10.Patch Record Empty)
    (pos : labelled a) (neg : labelled b) (found : machine.rule a b = some patch) :
    patch.rhs.AllLabels labelled := by
  cases a with
  | manager _ m => exact nomatch m
  | core a p =>
    cases b with
    | manager _ m => exact nomatch m
    | core b n =>
      obtain ⟨bit,_,more⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨rhs,rule,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      intro k cell member
      obtain ⟨⟨slot,t⟩,born,ident⟩ := List.mem_map.mp member
      cases ident
      exact newborn_hasRequest pos neg rule born

private theorem initial (A : Placement) (t : Term) :
    (implementation.initial A t).AllLabels labelled := by
  rintro i (⟨tag,r⟩ | ⟨_,m⟩) live
  · exact GroupedInitialFanDomain.init_fan_request live
  · exact nomatch m

/-- Every live fan on every presentation of a reachable graph has a request. -/
theorem fan_request (g : Live implementation) (rep : graphOf raw = g.val)
    (live : (i,.core tag rec) ∈ raw.nodes) : HasRequest tag rec := by
  have keep {s u k} (run : Schedule.Steps (PhysStep machine) k s u) :
      s.AllLabels labelled → u.AllLabels labelled := by
    induction run with
    | nil => exact id
    | cons edge _ ih =>
      obtain ⟨_,fire⟩ := edge
      exact fun old => ih (fire.allLabels births old)
  obtain ⟨A,t,_,_,path⟩ := g.property
  have all : (graphOf raw).AllLabels labelled := rep.symm ▸ keep path (initial A t)
  exact all _ _ live

theorem enabled_total : EnabledTotal implementation := by
  intro g raw rep i j pa nb active
  cases pa with
  | manager _ m => exact nomatch m
  | core a p =>
    cases nb with
    | manager _ m => exact nomatch m
    | core b n =>
      obtain ⟨d,selected⟩ : ∃ d, decision a b p n = some d := by
        by_cases both : a = .dupPos ∧ b = .dupNeg
        · obtain ⟨rfl,rfl⟩ := both
          obtain ⟨_,hp⟩ := Option.isSome_iff_exists.mp (fan_request g rep active.2.1 (.inl rfl))
          obtain ⟨_,hn⟩ := Option.isSome_iff_exists.mp (fan_request g rep active.2.2.1 (.inr rfl))
          simp [decision,hp,hn]
        · simp [decision,both]
      obtain ⟨rhs,found⟩ := Option.isSome_iff_exists.mp
        (nativeRhs_total a b active.2.2.2.1 active.2.2.2.2.1 d)
      simp [implementation,machine,FrontCopyMachine.rule,selected,found]

theorem terminal_iff_no_pair (g : Live implementation) :
    Schedule.Terminal (RunStep implementation) g ↔
      ∀ raw, graphOf raw = g.val → NoActivePair (cellSignature Record Empty) raw :=
  terminal_iff_clear enabled_total g

end S8S10.PortOrigin.FrontCopyAvailability
