import S8S10.CompleteFamilyScript

namespace S8S10.PortOrigin.FamilyScriptSearch

open Lamping Lambda
open Source (Addr)
open LampingProjection (encode address familyAt)
open RepresentativePortReplay (FamilyScript)

abbrev Plan := List (List Addr)
abbrev Test := List Addr × Addr

def visits (prior : Plan) (members : List Addr) : List Plan :=
  members.map fun last => prior ++ [members.erase last ++ [last]]

/-- Candidate generation uses only current source redexes and their
    upstream families. Disjoint members can occur last in turn. No
    completeness of this bounded search or of these orders is required. -/
def enumerate (keep : Lambda.Term → List Path → Path → Bool) (src mid : Lambda.Term)
    (prior : List Path) (history : Plan) : Nat → List Plan
  | 0 => []
  | fuel+1 =>
    let calls := (redexPositions mid).filter (keep mid prior)
    let families := (calls.filterMap (familyAt src prior)).eraseDups
    families.flatMap fun members =>
      let ps := members.map address
      match CompleteFamilyScript.round src mid prior members with
      | none => []
      | some z => visits history ps ++ enumerate keep src z.target (prior ++ members) (history ++ [ps]) fuel

def test? (plan : Plan) : Option Test := do
  return (plan.flatten.dropLast,← plan.flatten.getLast?)

def checked (t : S8S10.Term) (plans : List Plan) : List Test :=
  (plans.filter (CompleteFamilyScript.verify (encode t) (encode t) [])).filterMap test?

theorem checked_sound {t : S8S10.Term} {ps : List Plan} {a : Test} (has : a ∈ checked t ps) :
    FamilyScript t (a.1 ++ [a.2]) := by
  obtain ⟨plan,ok,found⟩ := List.mem_filterMap.mp has
  obtain ⟨last,h,eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  have splits := List.dropLast_concat_getLast (List.ne_nil_of_mem (List.mem_of_getLast? h))
  rw [List.getLast_of_getLast?_eq_some h] at splits
  simpa only [splits] using CompleteFamilyScript.sound (List.mem_filter.mp ok).2

end S8S10.PortOrigin.FamilyScriptSearch
