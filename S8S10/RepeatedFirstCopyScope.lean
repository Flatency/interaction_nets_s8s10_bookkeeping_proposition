import S8S10.RepeatedSuffixReportGap

namespace S8S10.PortOrigin.RepeatedFirstCopyScope
open Source (Addr)
open Development (Mark Marked)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial run step)
open MarkedScopeOrder (path pieces)

/-- Positive lookup agreement suffices for an occupied native cell. It uses
an actual realized variable history and the original input-graph owner. -/
theorem answer_sound (ct : t.Closed) (valid : VariableHistorySearch.Valid t ps st)
    (hit : VariableHistorySeed.answer (InputGraphBindingLookup.input t ct) st x = some b) :
    VariablePortReference.owner st.term x = some b := by
  obtain ⟨h,head,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨a,base,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  obtain ⟨real,hx⟩ := valid.sound x h (List.mem_of_mem_head? head)
  obtain ⟨z,binding,actual⟩ := real.sound ct
  have transported (h : SourceVariableHistory.History) :
      (Source.binderAt t h.variable.origin).map (VariableHistorySeed.transport h) = h.binding t := by
    induction h with
    | source => rfl
    | copy m h ih =>
      change (Source.binderAt t h.variable.origin).map _ = (h.binding t).map _
      rw [← ih,Option.map_map]; rfl
  have eq := transported h
  rw [hx,← InputGraphBindingLookup.input_eq ct _,base,Option.map_some,binding] at eq
  exact hx ▸ (Option.some.inj eq).symm ▸ actual

theorem owner_prefix (ran : run (initial t) ps = some s)
    (bound : VariablePortReference.owner s x = some b) : path b <+: path x := by
  obtain ⟨v,a,hx,hb,lex⟩ := (VariablePortReference.owner_iff ran).mp bound
  obtain ⟨_,rest,under,_,_⟩ := LexicalSubterm.binder_iff.mp lex
  exact (MarkedScopeOrder.prefix_iff (MarkedScopeOrder.reachable
    (FiniteSourceHistory.reach_of_run ran)) hb hx).mpr ⟨.body :: rest,under.symm⟩

private theorem separator {a b : Addr} {x y : List (Option Branch)}
    (p : a.map some ++ none :: x <+: b.map some ++ none :: y) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons e a ih =>
    cases b with
    | nil => simp at p
    | cons d b =>
      simp only [List.map_cons,List.cons_append,List.cons_prefix_cons,Option.some.injEq] at p
      rw [p.1,ih p.2]

private theorem starts (m : Mark) (h : m.copies = a :: xs) :
    ∃ rest, path m = none :: (a.map some ++ none :: rest) := by
  cases xs <;> simp [path,pieces,SourceMarkWords.code,h]

theorem first_of_prefix (p : path a <+: path b)
    (ha : a.copies = x :: xs) (hb : b.copies = y :: ys) : x = y := by
  obtain ⟨_,left⟩ := starts a ha
  obtain ⟨_,right⟩ := starts b hb
  rw [left,right,List.cons_prefix_cons] at p
  exact separator p.2

/-- Two live copy roots above one position must have the same first use.
The result needs source reachability, not a selected fan patch. -/
theorem first_of_common (ran : run (initial t) ps = some s)
    (left : markAt s p = some a) (right : markAt s q = some b)
    (lp : p <+: v) (rp : q <+: v)
    (ha : a.copies = x :: xs) (hb : b.copies = y :: ys) : x = y := by
  have ord := MarkedScopeOrder.reachable (FiniteSourceHistory.reach_of_run ran)
  rcases List.prefix_or_prefix_of_prefix lp rp with h | h
  · exact first_of_prefix ((MarkedScopeOrder.prefix_iff ord left right).mpr h) ha hb
  · exact (first_of_prefix ((MarkedScopeOrder.prefix_iff ord right left).mpr h) hb ha).symm

theorem lookup_sound (h : SourceMarkWords.address? s (SourceMarkWords.code x) = some v) :
    markAt s v = some x := by
  have ok := List.find?_some (p := fun p => (markAt s p).map SourceMarkWords.code == some (SourceMarkWords.code x)) h
  obtain ⟨y,atY,eq⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp ok)
  cases x with | mk origin copies =>
    cases y with | mk other past =>
      have split_ := congrArg List.reverse eq
      simp [SourceMarkWords.code] at split_
      obtain ⟨rfl,rfl⟩ := split_
      exact atY

theorem resolve_mark (d : DynamicCopySockets.Pin) (h : d.resolve s u cut = some loc) :
    ∃ m, markAt u loc = some (Lineage.inserted d.use m) := by
  unfold DynamicCopySockets.Pin.resolve at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,found,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp h
  cases last
  exact ⟨m,lookup_sound found⟩

theorem event_step (hit : DynamicCopySockets.event g s tree = some (c,u)) : step s c = some u := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨owner,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨z,fire,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  exact fire

/-- Marking cannot turn an empty address-level cell into an occupied cell. -/
theorem markings_nonempty (hit : BindingChoice.binding (LampingSourceTableReader.markings s rows) i j) :
    ∃ vs, rows i j = some vs ∧ vs ≠ [] := by
  cases eq : rows i j with
  | none => simp [BindingChoice.binding,LampingSourceTableReader.markings,eq] at hit
  | some vs =>
    refine ⟨vs,rfl,?_⟩
    rintro rfl
    simp [BindingChoice.binding,LampingSourceTableReader.markings,eq] at hit
end S8S10.PortOrigin.RepeatedFirstCopyScope
