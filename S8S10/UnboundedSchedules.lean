import S8S10.Schedule

namespace S8S10.Schedule

/-- For a one-step diamond, a terminating schedule would bound the length
    of every prefix, even if the long prefixes are chosen independently. -/
theorem no_halt_of_unbounded (diamond : Diamond R)
    (long : ∀ k : Nat, ∃ n u, k < n ∧ Steps R n s u) (pre : Steps R m s t) :
    ¬ Terminal R t := by
  intro stop
  obtain ⟨_,_,larger,other⟩ := long m
  obtain ⟨_,length,_⟩ := completePrefix diamond pre stop other
  omega

/-- Existence of an infinite schedule is included so that an assertion
    about all maximal schedules also has a witness. -/
theorem divergent_maximal (noHalt : ∀ {m t}, Steps R m s t → ¬ Terminal R t) :
    InfiniteRun R s ∧ ∀ {out}, MaximalRun R s out → out = none := by
  classical
  let Reach := {t // ∃ m, Steps R m s t}
  have next (t : Reach) : ∃ u : Reach, R t.val u.val := by
    obtain ⟨m,pre⟩ := t.property
    have enabled : ∃ u, R t.val u :=
      Classical.byContradiction (fun stalled => noHalt pre (fun u e => stalled ⟨u,e⟩))
    obtain ⟨u,edge⟩ := enabled
    exact ⟨⟨u,m+1,pre.snoc edge⟩,edge⟩
  let path : Nat → Reach := Nat.rec ⟨s,0,.nil⟩ (fun _ t => (next t).choose)
  refine ⟨⟨fun k => (path k).val,rfl,fun k => (next (path k)).choose_spec⟩,?_⟩
  intro out run
  cases run with
  | infinite => rfl
  | finite pre terminal => exact False.elim (noHalt pre terminal)

end S8S10.Schedule
