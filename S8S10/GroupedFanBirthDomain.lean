import S8S10.GroupedRequestMachine

namespace S8S10.PortOrigin.GroupedFanBirthDomain

open GroupedRequestOrigins (Label Request Route route spread localNewborn)
open GroupedRequestMachine (Record Node)

def HasRequest (a : Tag) (r : Record) : Prop :=
  (a = .dupPos ∨ a = .dupNeg) → (r.bind Label.request).isSome

private def isFan (a : Tag) := a == .dupPos || a == .dupNeg

private theorem isFan_iff (a : Tag) : isFan a ↔ a = .dupPos ∨ a = .dupNeg := by
  simp [isFan]

private def safeRoute (obj : Tag) : Route → Bool
  | .copy _ => isFan obj
  | .front _ _ => true

/-- For a newborn fan, the wiring must expose a front or a copy of a fan.
    This finite check depends only on the rule table and socket wiring. -/
private def wired (a b : Tag) (rhs : Net Tag) (slot : Nat) :=
  let left := a == .dupPos
  a != .eraPos && b != .eraNeg && (left || b == .dupNeg) &&
    (route rhs left (if left then b else a) slot).any (safeRoute (if left then b else a))

set_option maxRecDepth 8192 in
private theorem table (a b : Tag) (d : Bool) :
    (nativeRhs d a b).all (fun rhs => rhs.nodes.all fun (slot,t) => !isFan t || wired a b rhs slot) := by
  cases a <;> cases b <;> cases d <;> decide +kernel

private theorem spread_request (q : Request) {data : Record} (input : HasRequest obj data)
    (ok : (route rhs left obj slot).any (safeRoute obj)) :
    ((spread rhs left obj q data slot).bind Label.request).isSome := by
  obtain ⟨r,routed,safe⟩ := (Option.any_eq_true _ _).mp ok
  cases r with
  | front aux bs => simp [spread,routed,Label.request]
  | copy branch =>
    have has := input ((isFan_iff obj).mp safe)
    cases data with
    | none => contradiction
    | some lab =>
      cases lab <;> simp_all [spread,Label.copied,Label.request]

/-- Fan requests are preserved by every local birth in any selected native
    rewrite, for either value of the pairing bit. -/
theorem newborn_hasRequest (hp : HasRequest a p) (hn : HasRequest b n)
    (patch : nativeRhs d a b = some rhs) (birth : (slot,t) ∈ rhs.nodes) :
    HasRequest t (localNewborn a b p n rhs slot) := by
  intro fan
  have rules := table a b d
  rw [patch] at rules
  have tested := List.all_eq_true.mp rules (slot,t) birth
  simp only [(isFan_iff t).mpr fan,Bool.not_true,Bool.false_or] at tested
  simp only [wired,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,beq_iff_eq] at tested
  obtain ⟨⟨⟨ha,hb⟩,either⟩,ok⟩ := tested
  by_cases left : a = .dupPos
  · subst a
    obtain ⟨q,hr⟩ := Option.isSome_iff_exists.mp (hp (.inl rfl))
    simpa [localNewborn,hb,hr] using
      (spread_request q hn (by simpa using ok) (left := true) (rhs := rhs) (slot := slot))
  · obtain rfl := either.resolve_left left
    have no : (a == .dupPos) = false := beq_eq_false_iff_ne.mpr left
    obtain ⟨q,hr⟩ := Option.isSome_iff_exists.mp (hn (.inr rfl))
    simpa [localNewborn,ha,no,hr] using
      (spread_request q hp (by simpa [no,left] using ok) (left := false) (rhs := rhs) (slot := slot))

/-- Membership in the actual machine patch, including its record, implies
    the same invariant for that output node. -/
theorem patch_hasRequest (hp : HasRequest a p) (hn : HasRequest b n)
    {patch : S8S10.Patch Record Empty}
    (fired : GroupedRequestMachine.machine.rule (.core a p) (.core b n) = some patch)
    (birth : (slot,.core t r) ∈ patch.rhs.nodes) : HasRequest t r := by
  change GroupedRequestMachine.rule (.core a p) (.core b n) = some patch at fired
  simp only [GroupedRequestMachine.rule] at fired
  obtain ⟨d,_,h⟩ := Option.bind_eq_some_iff.mp fired
  obtain ⟨rhs,rule,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨⟨k,u⟩,member,ident⟩ := List.mem_map.mp birth
  cases ident
  exact newborn_hasRequest hp hn rule member

end S8S10.PortOrigin.GroupedFanBirthDomain
