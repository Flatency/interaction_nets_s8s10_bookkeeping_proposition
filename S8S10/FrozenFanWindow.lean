import S8S10.FrozenFanContact

namespace S8S10.PortOrigin.FrozenFanContact

open Development (Mark Marked)
open DynamicBinderContact (Bound Contact)
open DynamicBinderPorts (found_use under)
open FiniteSourceHistory (Reach initial)
open RepeatedSource (markAt)
open SourceMarkWords (code words Free address?)

/-- All coordinates in this predicate are ordinary source positions in or
    underneath one beta redex. Nothing in it executes a fan rule. -/
def Exposed (d : Site) (s : Marked) : Prop :=
  ∃ c : Contact s d.binder d.rows d.cols, ∃ app,
    d.rows.uses.first ≠ d.rows.uses.second ∧
    markAt c.window.inner app = some d.application ∧
    Bound c.window.inner (d.cols.uses.get d.column) (app ++ [if d.argument then .arg else .fn]) ∧
    ∀ i, ∃ v, Bound c.window.body (d.rows.uses.get i) v

private theorem read_address (hit : address? s (code m) = some p) : markAt s p = some m := by
  have passed : (markAt s p).map code == some (code m) :=
    List.find?_some (p := fun a => (markAt s a).map code == some (code m)) hit
  have eq := beq_iff_eq.mp passed
  obtain ⟨n,read,same⟩ := Option.map_eq_some_iff.mp eq
  have copies := List.append_inj_left' same (by rfl)
  have origin := congrArg List.getLast? same
  simp only [code,List.getLast?_concat,Option.some.injEq] at origin
  have key : n = m := by cases n; cases m; congr
  exact key ▸ read

private theorem free_subtree (free : Free (words s)) (sub : RepeatedLocalHistory.subtree s p = some part) :
    Free (words part) := by
  induction p generalizing s with
  | nil => obtain rfl : s = part := by simpa [RepeatedLocalHistory.subtree] using sub
           exact free
  | cons d ds ih =>
    cases s with
    | var => cases d <;> contradiction
    | lam m s =>
      cases d <;> try contradiction
      exact ih free.tail sub
    | app m l r =>
      cases d with
      | fn => exact ih (List.pairwise_append.mp free.tail).1 sub
      | arg => exact ih (List.pairwise_append.mp free.tail).2.1 sub
      | body => contradiction

private theorem inner_free (legal : Reach (initial t) s) (c : Contact s m rows cols) :
    Free (words c.window.inner) := by
  apply free_subtree (p := c.cut ++ (.arg :: (c.owner ++ [.body])))
    (SourceMarkWords.preserves legal (SourceMarkWords.initial_free t))
  rw [CompiledIdentityWindows.subtree_append,c.window.redex]
  change RepeatedLocalHistory.subtree c.window.arg (c.owner ++ [.body]) = some c.window.inner
  rw [CompiledIdentityWindows.subtree_append,c.window.binder]
  simp [RepeatedLocalHistory.subtree]

theorem cells_of_exposed (legal : Reach (initial t) s) (obs : Exposed d s) (i j : Bool) :
    d.cell s i j = some (if i = j then [d.wire i] else []) := by
  obtain ⟨c,app,apart,atApp,atUse,rows⟩ := obs
  obtain ⟨v,hv⟩ := rows i
  obtain ⟨z,hz⟩ := rows j
  have left := (DynamicBinderContact.find_row legal c.window).mpr hv
  have right := (DynamicBinderContact.find_row legal c.window).mpr hz
  have use := (DynamicBinderContact.find_col legal c.window).mpr atUse
  have addr := SourceMarkWords.address_of_read (inner_free legal c) atApp
  obtain ⟨u,step⟩ := CompiledForkBeta.step_here c.window.redex
  have variableMark := (c.window.marks step left use).1
  have ownerMark := (c.window.marks step right use).2
  have defined : (d.cell s i j).isSome := by
    simp [Site.cell,guard,apart,DynamicBinderContact.recover legal c.window,addr,use,left,right,step,
      List.append_assoc,variableMark,ownerMark]
    by_cases bound : Source.binderAt u.erase (c.cut ++ (v ++ (c.owner ++ .body ::
        (app ++ [if d.argument then .arg else .fn])))) = some (c.cut ++ (z ++ c.owner)) <;> simp [bound]
  obtain ⟨ws,h⟩ := Option.isSome_iff_exists.mp defined
  exact h.trans (congrArg some (cell_value h))

private theorem source_of_cell {d : Site} (hit : d.cell s i j = some ws) :
    ∃ c : Contact s d.binder d.rows d.cols, DynamicBinderContact.discover s d.binder d.rows d.cols = some c ∧
      ∃ app, address? c.window.inner (code d.application) = some app ∧
        d.rows.uses.first ≠ d.rows.uses.second ∧
        Bound c.window.inner (d.cols.uses.get d.column) (app ++ [if d.argument then .arg else .fn]) ∧
        ∃ v, Bound c.window.body (d.rows.uses.get i) v := by
  obtain ⟨_,yes,h⟩ := Option.bind_eq_some_iff.mp hit
  have apart : d.rows.uses.first ≠ d.rows.uses.second := by
    intro same
    simp [same,guard] at yes
  obtain ⟨c,found,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨app,addr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨child,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,test,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,_⟩ := Option.bind_eq_some_iff.mp h
  have atChild : app ++ [if d.argument then Branch.arg else .fn] = child := by
    by_cases eq : app ++ [if d.argument then Branch.arg else .fn] = child
    · exact eq
    · simp [eq,guard] at test
  exact ⟨c,found,app,addr,apart,atChild ▸ found_use hx,v,found_use hv⟩

/-- Necessary and sufficient source-side domain of the four-port selector. -/
theorem select_iff (legal : Reach (initial t) s) (d : Site) :
    BindingChoice.select (d.cell s) = some b ↔ Exposed d s ∧ b = true := by
  constructor
  · intro hit
    have all := ((BindingChoice.select_eq_some_iff ..).mp hit).1
    have evidence (i : Bool) := source_of_cell (Option.some_get (all i false)).symm
    obtain ⟨c,found,app,addr,apart,operand,_⟩ := evidence false
    refine ⟨⟨c,app,apart,read_address addr,operand,?_⟩,Option.some.inj (hit.symm.trans (choice all))⟩
    intro i
    obtain ⟨c',other,_,_,_,_,row⟩ := evidence i
    obtain rfl := Option.some.inj (found.symm.trans other)
    exact row
  · rintro ⟨seen,rfl⟩
    exact choice (fun i j => by simp [cells_of_exposed legal seen i j])

theorem source_iff (src : r.source? = some t) :
    query r p n moves = some b ↔
      (∃ d s, locate r p n = some d ∧ FiniteSourceHistory.run (initial t) moves = some s ∧ Exposed d s) ∧
      b = true := by
  constructor
  · intro yes
    obtain ⟨d,loc,rest⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨t',origin,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj (src.symm.trans origin)
    obtain ⟨s,legal,answer⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨seen,bit⟩ := (select_iff (FiniteSourceHistory.reach_of_run legal) d).mp answer
    exact ⟨⟨d,s,loc,legal,seen⟩,bit⟩
  · rintro ⟨⟨d,s,loc,legal,seen⟩,rfl⟩
    simp [query,loc,src,legal,(select_iff (FiniteSourceHistory.reach_of_run legal) d).mpr ⟨seen,rfl⟩]

end S8S10.PortOrigin.FrozenFanContact
