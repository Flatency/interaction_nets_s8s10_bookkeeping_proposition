import S8S10.VariableHistorySearch

namespace S8S10.PortOrigin.VariableHistoryWindows

open VariableHistorySearch (State Valid start advance walk)
open FiniteSourceHistory (initial run step)
open Source (Addr)

/-- Reject a bad suffix even when an earlier prefix passed the observation.
    Valid scripts retain every prefix in chronological order, including zero. -/
def prefixes (v : State) : List Addr → Option (List State)
  | [] => some [v]
  | c :: cs => do
    let s ← step v.term c
    let rest ← prefixes (advance v c s) cs
    return v :: rest

theorem legal : (prefixes v xs).isSome = (run v.term xs).isSome := by
  induction xs generalizing v with
  | nil => rfl
  | cons c cs ih =>
    cases fire : step v.term c with
    | none => simp [prefixes,run,fire]
    | some s =>
      have e := ih (v := advance v c s)
      change _ = (run s cs).isSome at e
      cases h : prefixes (advance v c s) cs <;> simp_all [prefixes,run]

theorem cut (all_ : prefixes v xs = some vs) :
    z ∈ vs ↔ ∃ pre tail, xs = pre ++ tail ∧ walk v pre = some z := by
  induction xs generalizing v vs with
  | nil =>
    cases Option.some.inj all_
    constructor
    · intro h; obtain rfl := List.mem_singleton.mp h; exact ⟨[],[],rfl,rfl⟩
    · rintro ⟨pre,tail,empty,go⟩
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp empty.symm
      cases Option.some.inj go; exact List.mem_singleton_self _
  | cons c cs ih =>
    obtain ⟨s,fire,rest⟩ := Option.bind_eq_some_iff.mp all_
    obtain ⟨ws,next,last⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj last
    constructor
    · intro mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨[],_,rfl,rfl⟩
      · obtain ⟨pre,tail,rfl,ok⟩ := (ih next).mp old
        exact ⟨c::pre,tail,rfl,by simpa [walk,fire] using ok⟩
    · rintro ⟨pre,tail,path,ok⟩
      cases pre with
      | nil =>
        cases Option.some.inj ok; exact List.mem_cons_self ..
      | cons d ds =>
        obtain ⟨rfl,len⟩ := List.cons.inj path
        exact List.mem_cons_of_mem _ ((ih next).mpr ⟨ds,tail,len,by simpa [walk,fire] using ok⟩)

theorem walk_term (go : walk v ps = some u) : run v.term ps = some u.term := by
  induction ps generalizing v with
  | nil => cases Option.some.inj go; rfl
  | cons c cs ih =>
    obtain ⟨s,fire,rest⟩ := Option.bind_eq_some_iff.mp go
    simpa [run,fire] using ih rest

/-- Transfer between membership of the executable prefix enumeration and a
    cut of the legal source history. Each emitted state carries all live
    variable histories for the part that precedes that cut. -/
theorem visited (all_ : prefixes (VariableHistorySearch.start t) xs = some vs) (mem : z ∈ vs) :
    ∃ pre tail fin, xs = pre ++ tail ∧ Valid t pre z ∧ run z.term tail = some fin := by
  obtain ⟨pre,tail,len,go⟩ := (cut all_).mp mem
  have h := walk_term go
  obtain ⟨u,found,_,valid⟩ := VariableHistorySearch.replay h
  cases Option.some.inj (found.symm.trans go)
  have full : (run (VariableHistorySearch.start t).term xs).isSome = true := (legal (v  := VariableHistorySearch.start t) (xs := xs)).symm.trans (by simp [all_])
  rw [len,FiniteSourceHistory.run_append,h,Option.bind_some] at full
  obtain ⟨fin,rem⟩ := Option.isSome_iff_exists.mp full
  exact ⟨pre,tail,fin,len,valid,rem⟩

theorem visits (len : xs = pre ++ tail) (first : run (initial t) pre = some s) (last : run s tail = some fin) :
    ∃ vs z, prefixes (VariableHistorySearch.start t) xs = some vs ∧ z ∈ vs ∧ z.term = s ∧ Valid t pre z := by
  have full : run (VariableHistorySearch.start t).term xs = some fin := by rw [len,FiniteSourceHistory.run_append]; exact Option.bind_eq_some_iff.mpr ⟨_,first,last⟩
  have ok : (prefixes (VariableHistorySearch.start t) xs).isSome = true := (legal (v  := VariableHistorySearch.start t) (xs := xs)).trans (by simp [full])
  obtain ⟨vs,all_⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨z,go,atZ,valid⟩ := VariableHistorySearch.replay first
  exact ⟨vs,z,all_,(cut all_).mpr ⟨_,_,len,go⟩,atZ,valid⟩

end S8S10.PortOrigin.VariableHistoryWindows
