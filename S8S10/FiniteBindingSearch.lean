import S8S10.FiniteBindingQuery
import S8S10.DynamicBinderSearch

namespace S8S10.PortOrigin.FiniteBindingSearch

open Development (Mark)
open Source (Addr)
open VariableHistorySearch (State Valid advance)
open FiniteBindingQuery (Query sample lookup Observes)
open FiniteSourceHistory (addresses run initial step findScript)
open VariableHistorySeed (Certifies entries)
open VariablePortReference (owner)

def passes (q : Query) (b : Bool) (f : Mark → Option Mark) :=
  ((sample q f).bind BindingChoice.select) == some b

/-- Search actual source beta positions and return the path that witnesses
    this answer. Exhaustion at a finite bound does not rule out a later hit. -/
def seek (q : Query) (env : List (Addr × Addr)) (b : Bool) : Nat → State → Option (List Addr)
  | 0, v => if passes q b (lookup env v) then some [] else none
  | n+1, v => if passes q b (lookup env v) then some [] else
      (addresses v.term).findSome? fun p => do
        let u ← step v.term p
        return p :: (← seek q env b n (advance v p u))

theorem agrees (ct : t.Closed) (seed : Certifies t (FiniteBindingQuery.needs q) env) (v : Valid t xs s) :
    seek q env b n s = findScript (fun u => passes q b (owner u)) n s.term := by
  have here : passes q b (lookup env s) = passes q b (owner s.term) := by
    simp only [passes,FiniteBindingQuery.checked ct v seed]
  induction n generalizing xs s with
  | zero => simp [seek,findScript,here]
  | succ n ih =>
    rw [seek,findScript,here]
    congr 1
    apply congrArg (fun f => s.term |> addresses |>.findSome? f)
    funext p
    cases fire : step s.term p with
    | none => rfl
    | some u =>
      have next := VariableHistorySearch.at_next v fire
      have eq := ih next (by simp only [passes,FiniteBindingQuery.checked ct next seed])
      change (seek q env b n (advance s p u)).bind _ = (findScript _ n u).bind _
      rw [eq]; rfl

def find (t : Term) (q : Query) (b : Bool) (budget : Nat) :=
  seek q (entries t (FiniteBindingQuery.needs q)) b budget (VariableHistorySearch.start t)

private theorem found_iff :
    passes q b f = true ↔ FiniteBindingQuery.admissible q f = true ∧
      BindingChoice.select (FiniteBindingQuery.table q f) = some b := by
  cases gate : FiniteBindingQuery.admissible q f <;> simp [passes,sample,gate]

theorem sound (ct : t.Closed) (found : find t q b n = some xs) :
    xs.length ≤ n ∧ ∃ w, Observes t q xs w ∧ BindingChoice.select w = some b := by
  unfold find at found
  rw [agrees ct (VariableHistorySeed.certify ct _) (VariableHistorySearch.at_start _)] at found
  obtain ⟨le,s,go,yes⟩ := FiniteSourceHistory.findScript_sound found
  obtain ⟨gate,pick⟩ := found_iff.mp yes
  exact ⟨le,_,⟨xs,[],s,s,by simp,go,rfl,gate,rfl⟩,pick⟩

theorem exact_iff (ct : t.Closed) : (find t q b n).isSome = true ↔
    ∃ xs w, xs.length ≤ n ∧ Observes t q xs w ∧ BindingChoice.select w = some b := by
  constructor
  · intro h
    obtain ⟨xs,found⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨le,w,obs,pick⟩ := sound ct found
    exact ⟨xs,w,le,obs,pick⟩
  · rintro ⟨xs,_,le,⟨pre,tail,s,fin,rfl,go,_,gate,rfl⟩,picked⟩
    unfold find
    rw [agrees ct (VariableHistorySeed.certify ct _) (VariableHistorySearch.at_start _)]
    have short : pre.length ≤ n := by simp only [List.length_append] at le; omega
    exact FiniteSourceHistory.findScript_complete short go (found_iff.mpr ⟨gate,picked⟩)

end S8S10.PortOrigin.FiniteBindingSearch
