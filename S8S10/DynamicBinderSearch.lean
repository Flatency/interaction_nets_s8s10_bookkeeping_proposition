import S8S10.DynamicBinderSpec

namespace S8S10.PortOrigin.FiniteSourceHistory

open Development (Marked)
open Source (Addr)

/-- Return one checked finite script within the beta budget, including
    the empty script if the initial snapshot already witnesses the test. -/
def findScript (test : Marked → Bool) : Nat → Marked → Option (List Addr)
  | 0,s => if test s then some [] else none
  | fuel+1,s => if test s then some [] else (addresses s).findSome? fun p => do
      let v ← step s p
      return p :: (← findScript test fuel v)

theorem findScript_sound (hit : findScript test fuel s = some moves) :
    moves.length ≤ fuel ∧ ∃ u, run s moves = some u ∧ test u = true := by
  induction fuel generalizing s moves with
  | zero =>
    simp only [findScript] at hit
    split at hit <;> cases hit
    exact ⟨Nat.zero_le _,s,rfl,by assumption⟩
  | succ fuel ih =>
    simp only [findScript] at hit
    split at hit
    · cases hit
      exact ⟨Nat.zero_le _,s,rfl,by assumption⟩
    · obtain ⟨p,_,branch⟩ := List.exists_of_findSome?_eq_some hit
      obtain ⟨v,fire,branch⟩ := Option.bind_eq_some_iff.mp branch
      obtain ⟨tail,more,e⟩ := Option.bind_eq_some_iff.mp branch
      cases e
      obtain ⟨bound,u,rest,ok⟩ := ih more
      exact ⟨Nat.succ_le_succ bound,u,by simp [run,fire,rest],ok⟩

theorem findScript_complete (bound : moves.length ≤ fuel) (legal : run s moves = some u) (ok : test u = true) :
    (findScript test fuel s).isSome = true := by
  induction moves generalizing s fuel with
  | nil => cases legal; cases fuel <;> simp [findScript,ok]
  | cons p ps ih =>
    cases fuel with
    | zero => simp at bound
    | succ n =>
      unfold findScript
      split
      · rfl
      · obtain ⟨v,fire,tail⟩ := Option.bind_eq_some_iff.mp legal
        obtain ⟨xs,found⟩ := Option.isSome_iff_exists.mp (ih (Nat.le_of_succ_le_succ bound) tail)
        have mem := (List.mem_filter.mp (mem_redexAddresses.mpr ⟨v,fire⟩)).1
        exact List.findSome?_isSome_iff.mpr ⟨p,mem,by simp [fire,found]⟩

end S8S10.PortOrigin.FiniteSourceHistory

namespace S8S10.PortOrigin.DynamicBinderSearch

open FiniteSourceHistory (findScript initial run)

def search (r : RefState) (p n fuel : Nat) := do
  let d ← DynamicBinderMeeting.locate r p n
  let t ← r.source?
  findScript (fun s => (BindingChoice.select (d.cell s)).isSome) fuel (initial t)

theorem sound (hit : search r p n fuel = some moves) :
    moves.length ≤ fuel ∧ DynamicBinderMeeting.query r p n moves = some false := by
  obtain ⟨d,loc,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨t,source,found⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨bound,u,legal,ok⟩ := FiniteSourceHistory.findScript_sound found
  obtain ⟨bit,choice⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨vis,rfl⟩ := (DynamicBinderContact.answer_iff (FiniteSourceHistory.reach_of_run legal) d).mp choice
  exact ⟨bound,(DynamicBinderMeeting.query_iff source).mpr ⟨⟨d,u,DynamicBinderMeeting.locate_iff.mp loc,legal,vis⟩,rfl⟩⟩

theorem complete (hit : DynamicBinderMeeting.query r p n moves = some bit) (bound : moves.length ≤ fuel) :
    (search r p n fuel).isSome = true := by
  obtain ⟨d,loc,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨t,source,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨s,legal,choice⟩ := Option.bind_eq_some_iff.mp rest
  simpa [search,loc,source] using FiniteSourceHistory.findScript_complete
    (test := fun s => (BindingChoice.select (d.cell s)).isSome) bound legal (Option.isSome_iff_exists.mpr ⟨bit,choice⟩)

/-- The unbounded semantic domain is precisely the increasing union of
    finite successful searches, for any reference state and queried pair. -/
theorem covered_iff : DynamicBinderSpec.Covered r p n ↔ ∃ fuel, (search r p n fuel).isSome = true := by
  constructor
  · rintro ⟨moves,_,hit⟩
    exact ⟨moves.length,complete hit (Nat.le_refl _)⟩
  · rintro ⟨fuel,ok⟩
    obtain ⟨moves,hit⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨moves,false,(sound hit).2⟩

end S8S10.PortOrigin.DynamicBinderSearch
