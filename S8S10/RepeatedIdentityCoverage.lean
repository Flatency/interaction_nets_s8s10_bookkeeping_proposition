import S8S10.SingleIdentityScheduleAudit
import S8S10.RepeatedAllScheduleContacts

namespace S8S10.PortOrigin.RepeatedIdentityCoverage

open Schedule (Steps)
open HistoryOracle (LiveFan)
open FrontCopyFanHistory (compareRequests)
open RepeatedTrace (initial)
open RepeatedCoverageFrontier (closed)
open RepeatedAllScheduleContacts (donor classify producer)
open ProducerBindingTransport (Same)
open Source (Addr)

theorem locate_eq (base : r.initialNet = u.initialNet) (left : LiveFan r p n) (right : LiveFan u a b)
    (same : Same r p n u a b) : GeneralIdentityBindings.locate r p n = GeneralIdentityBindings.locate u a b :=
  SingleIdentityScheduleAudit.locate_eq base left right same

theorem query_eq (src : r.source? = u.source?) (base : r.initialNet = u.initialNet)
    (left : LiveFan r p n) (right : LiveFan u a b) (same : Same r p n u a b) (moves : List Addr) :
    GeneralIdentityBindings.query r p n moves = GeneralIdentityBindings.query u a b moves :=
  SingleIdentityScheduleAudit.query_eq src base left right same moves

theorem donor_query (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (hit : classify r p n = some i) (moves : List Addr) :
    GeneralIdentityBindings.query r p n moves =
      GeneralIdentityBindings.query (donor i).state (donor i).positive (donor i).negative moves := by
  obtain ⟨_,old⟩ := RepeatedAllScheduleContacts.donor_reached i
  apply query_eq ((RefState.source_of_steps closed pre).trans (RefState.source_of_steps closed old).symm)
    ((RefState.initialNet_steps pre).trans (RefState.initialNet_steps old).symm)
    live (RepeatedAllScheduleContacts.donor_live i)
  exact ⟨producer i,RepeatedAllScheduleContacts.classify_iff.mp hit,RepeatedAllScheduleContacts.named_at i⟩

def script (i : Fin 6) : List Addr := if i = 3 then [] else [[]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : ∀ i : Fin 6, 3 ≤ i.val →
    GeneralIdentityBindings.query (donor i).state (donor i).positive (donor i).negative (script i) = some true ∧
    (4 ≤ i.val → GeneralIdentityBindings.query (donor i).state (donor i).positive (donor i).negative [] = none) := by
  decide +kernel

/-- On every native schedule the outer identity is visible immediately.
    Both residual calls use the same single root beta as the source prefix. -/
theorem query (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (hit : classify r p n = some i) (late : 3 ≤ i.val) :
    GeneralIdentityBindings.query r p n (script i) = some true :=
  (donor_query pre live hit _).trans ((verified i late).1)

theorem zero_gap (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (hit : classify r p n = some i) (call : 4 ≤ i.val) : GeneralIdentityBindings.answer r p n 0 = none := by
  cases found : GeneralIdentityBindings.answer r p n 0 with
  | none => rfl
  | some b =>
    obtain ⟨moves,bound,seen⟩ := GeneralIdentityBindings.answer_iff.mp found
    obtain rfl : moves = [] := List.length_eq_zero_iff.mp (by omega)
    rw [donor_query pre live hit,((verified i (by omega)).2 call)] at seen
    contradiction

theorem budget (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (hit : classify r p n = some i) (late : 3 ≤ i.val) :
    GeneralIdentityBindings.answer r p n (script i).length = some true :=
  GeneralIdentityBindings.answer_iff.mpr ⟨script i,Nat.le_refl _,query pre live hit late⟩

export SingleIdentityScheduleAudit (lookup)

/-- All six waiting fan classes on all native schedules are covered at a
    common source budget of one. There is no stored schedule or donor in
    the lookup itself. -/
theorem covered : NativeCoverageTree.Covered (lookup 1) compareRequests initial := by
  intro k r p n pre live
  obtain ⟨i,_,hit⟩ := RepeatedAllScheduleContacts.live_class pre live
  cases old : FanBindingSearch.answer r p n 1 with
  | some b =>
    obtain ⟨ms,_,e⟩ := FanBindingSearch.answer_iff.mp old
    have physical : compareRequests r p n = b := by
      cases b with
      | false => exact (DynamicBinderSpec.agreement closed pre ⟨ms,false,e⟩).2
      | true => exact (FanBindingSearch.agreement closed pre ⟨ms,e⟩).2
    simp [lookup,old,physical]
  | none =>
    by_cases early : i.val < 3
    · have visible := RepeatedAllScheduleContacts.empty_probe pre live hit
      rw [if_pos early] at visible
      have proof := (FanBindingPrefix.probe_iff (xs := []) (RefState.source_of_steps closed pre) rfl).mp visible
      have exists_ : FanBindingSearch.answer r p n 1 = some (compareRequests r p n) :=
        FanBindingSearch.answer_iff.mpr ⟨[],by decide,proof⟩
      rw [old] at exists_
      contradiction
    · have seen := query pre live hit (by omega)
      have bound : (script i).length ≤ 1 := by by_cases h : i = 3 <;> simp [script,h]
      have new_ := GeneralIdentityBindings.answer_iff.mpr ⟨script i,bound,seen⟩
      simp [lookup,old,new_,(GeneralIdentityBindings.agreement closed pre seen).2]

theorem call_gap (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (hit : classify r p n = some i) (later : 4 ≤ i.val) : lookup 0 r p n = none := by
  have fresh := zero_gap pre live hit later
  cases old : FanBindingSearch.answer r p n 0 with
  | none => simp [lookup,old,fresh]
  | some bit =>
    obtain ⟨xs,bound,seen⟩ := FanBindingSearch.answer_iff.mp old
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have yes := (FanBindingPrefix.probe_iff (xs := []) (RefState.source_of_steps closed pre) rfl).mpr seen
    rw [RepeatedAllScheduleContacts.empty_probe pre live hit,if_neg (by omega)] at yes
    contradiction

/-- One is the least common source budget for the two combined readers. -/
theorem not_covered_zero : ¬ NativeCoverageTree.Covered (lookup 0) compareRequests initial := by
  intro cover
  obtain ⟨_,pre⟩ := RepeatedAllScheduleContacts.donor_reached 4
  have live := RepeatedAllScheduleContacts.donor_live 4
  have hit : classify (donor 4).state (donor 4).positive (donor 4).negative = some 4 :=
    RepeatedAllScheduleContacts.classify_iff.mpr (RepeatedAllScheduleContacts.named_at 4)
  have gap := call_gap (i := 4) pre live hit (by decide)
  exact Option.noConfusion (gap.symm.trans (cover pre live))

end S8S10.PortOrigin.RepeatedIdentityCoverage
