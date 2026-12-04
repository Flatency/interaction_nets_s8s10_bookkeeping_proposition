import S8S10.ReferenceWindows

namespace S8S10.PortOrigin.IdentityForkSourceTable

open Compiler.CompiledForks (Origin rootLookup)
open Source (Addr subtermAt)
open Development (Marked)
open FiniteSourceHistory (initial run step log)
open ReferenceWindows (WindowAt)
open GroupedRequestMachine (absoluteUses)
open RepeatedLocalHistory (subtree contractumAt subtree_after_step)

variable {id : Nat}

/-- The retained occurrences have the compiler's order on each arm, with the left arm first. -/
def refs (cut : Addr) (d : Origin) (event : Nat) : List WindowAt :=
  (d.left.uses ++ d.right.uses).map fun site => ⟨event, cut ++ site.1⟩

def windows (cut : Addr) (d : Origin) : List Marked :=
  (CompiledIdentityBinding.sites d).map (CompiledIdentityWindows.identityCopy (cut ++ [.arg]))

def table (r : RefState) (cut : Addr) (d : Origin) (script : List Addr) (selected : List WindowAt)
    (i j : Bool) : Option (List SourceWindowBinding.Wire) :=
  let group := fun side arm => (absoluteUses d arm).map (IdentityGroupObservation.port (cut ++ [.arg]) side)
  ReferenceWindows.readGroups r script selected (group .binder i) (group .body j)

def defaultTable (r : RefState) (cut : Addr) (d : Origin) :=
  table r cut d [cut] (refs cut d 0)

private theorem log_last (legal : run s moves = some late) (fired : step late cut = some joined) :
    ∃ post, log (fun _ _ u => some u) s (moves ++ [cut]) = some post ∧
      post[moves.length]? = some joined := by
  induction moves generalizing s with
  | nil =>
    cases legal
    exact ⟨[joined],by simp [log,fired],rfl⟩
  | cons p ps ih =>
    obtain ⟨mid,hp,rest⟩ := Option.bind_eq_some_iff.mp legal
    obtain ⟨post,history,last⟩ := ih rest
    exact ⟨mid :: post,by simp [log,hp,history],by simpa using last⟩

private theorem mapM_of_hits {α β γ : Type} (f : α → Option β) (g : γ → α) (h : γ → β)
    (xs : List γ) (hits : ∀ x ∈ xs, f (g x) = some (h x)) :
    (xs.map g).mapM f = some (xs.map h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons,hits x (.head _),ih (fun y hy => hits y (.tail _ hy))]

private theorem fire_under (atPath : subtree late actual = some localTerm)
    (enabled : (step localTerm []).isSome) : ∃ joined, step late actual = some joined := by
  induction actual generalizing late with
  | nil =>
    obtain rfl : late = localTerm := by simpa [subtree] using atPath
    exact Option.isSome_iff_exists.mp enabled
  | cons edge tail ih =>
    cases late <;> cases edge <;> first | contradiction | (
      obtain ⟨u,hu⟩ := ih atPath
      first | exact ⟨_, by rw [FiniteSourceHistory.step_body,hu]; rfl⟩
            | exact ⟨_, by rw [FiniteSourceHistory.step_fn,hu]; rfl⟩
            | exact ⟨_, by rw [FiniteSourceHistory.step_arg,hu]; rfl⟩)

/-- The current redex may have moved. Its marked input at the selected event
    suffices to reconstruct every copied identity at its new global address. -/
theorem extract_relocated (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fork : rootLookup A t id = some d) (owner : d.owner = cut ++ [.fn])
    (redex : subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0))))
    (legal : run (initial t) moves = some late) (intact : subtree late actual = subtree (initial t) cut) :
    ReferenceWindows.extract r (moves ++ [actual]) (refs actual d moves.length) = some (windows cut d) := by
  obtain ⟨early,fire,found⟩ := CompiledIdentityWindows.initial_fork_identity fork owner redex
  have stamped := intact.trans (CompiledForkBeta.initial_subtree t cut)
  rw [redex,Option.map_some] at stamped
  obtain ⟨joined,fired⟩ := fire_under stamped (by rfl)
  have fixed : subtree joined actual = subtree early cut := by
    rw [subtree_after_step fired,subtree_after_step fire,contractumAt,contractumAt,intact]
  obtain ⟨post,history,last⟩ := log_last legal fired
  unfold ReferenceWindows.extract
  rw [RefState.source_of_steps closed pre]
  change ((log (fun _ _ u => some u) (initial t) (moves ++ [actual])).bind (fun states =>
    (refs actual d moves.length).mapM (fun w => states[w.event]?.bind
      (fun u => RepeatedLocalHistory.subtree u w.path)))) = _
  rw [history]
  simp only [Option.bind_some]
  let read := fun (w : WindowAt) => post[w.event]?.bind (fun u => RepeatedLocalHistory.subtree u w.path)
  let target := fun (site : Addr × Endpoint) =>
    CompiledIdentityWindows.identityCopy (cut ++ [.arg]) (d.owner ++ .body :: site.1)
  have all := mapM_of_hits read (fun site : Addr × Endpoint => (⟨moves.length,actual ++ site.1⟩ : WindowAt))
    target (d.left.uses ++ d.right.uses) (by
      intro site member
      simp only [read,last,Option.bind_some]
      rw [CompiledIdentityWindows.subtree_append,fixed,← CompiledIdentityWindows.subtree_append]
      rcases List.mem_append.mp member with l | r'
      · exact found false site l
      · exact found true site r')
  simpa [refs,windows,CompiledIdentityBinding.sites,absoluteUses,target,List.map_append,List.map_map,
    Function.comp_def,read] using all

/-- A disjoint prefix preserves the marked redex at its original address. -/
theorem extract_refs (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fork : rootLookup A t id = some d) (owner : d.owner = cut ++ [.fn])
    (redex : subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0))))
    (apart : ∀ p ∈ moves, SourceDisjointHistory.Apart p cut) (legal : run (initial t) moves = some late) :
    ReferenceWindows.extract r (moves ++ [cut]) (refs cut d moves.length) = some (windows cut d) :=
  extract_relocated closed pre fork owner redex legal (SourceDisjointHistory.run_subtree apart legal)

/-- Equality of lists here keeps the order of all lexical witnesses and every repetition. -/
theorem table_eq (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (seen : ReferenceWindows.extract r script selected = some (windows cut d)) :
    table r cut d script selected = fun i j =>
      IdentityGroupObservation.cell t (cut ++ [.arg]) (CompiledIdentityBinding.sites d)
        (absoluteUses d i) (absoluteUses d j) := by
  funext i j
  have decoded := RefState.source_of_steps closed pre
  unfold ReferenceWindows.extract at seen
  rw [decoded] at seen
  unfold table ReferenceWindows.readGroups
  rw [decoded]
  exact congrArg (fun ys : Option (List Marked) => ys.bind (fun ws => SourceWindowBinding.readGroups t ws
    ((absoluteUses d i).map (IdentityGroupObservation.port (cut ++ [.arg]) .binder))
    ((absoluteUses d j).map (IdentityGroupObservation.port (cut ++ [.arg]) .body)))) seen

theorem select (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fork : rootLookup A t id = some d)
    (redex : subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0))))
    (seen : ReferenceWindows.extract r script selected = some (windows cut d)) :
    BindingChoice.select (table r cut d script selected) = some true := by
  rw [table_eq closed pre seen]
  apply BindingChoice.select_by_occupancy
  · intro i j
    obtain ⟨ws,h,_⟩ := CompiledIdentityBinding.source_cells fork redex i j
    simp [h]
  · intro i j
    obtain ⟨ws,h,occupied⟩ := CompiledIdentityBinding.source_cells fork redex i j
    simpa [BindingChoice.binding,h,Patch.supports_ann] using occupied

theorem default_extract (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fork : rootLookup A t id = some d) (owner : d.owner = cut ++ [.fn])
    (redex : subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0)))) :
    ReferenceWindows.extract r [cut] (refs cut d 0) = some (windows cut d) :=
  extract_refs (moves := []) closed pre fork owner redex (by simp) rfl

theorem default_select (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fork : rootLookup A t id = some d) (owner : d.owner = cut ++ [.fn])
    (redex : subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0)))) :
    BindingChoice.select (defaultTable r cut d) = some true :=
  select closed pre fork redex (default_extract closed pre fork owner redex)

/-- Both reference schedules and both lists of source event references may differ. -/
theorem independent (closed : t.Closed)
    (first : Schedule.Steps (RefStep o) k (refInit A t) r)
    (second : Schedule.Steps (RefStep o') k' (refInit A' t) r')
    (left : ReferenceWindows.extract r script selected = some (windows cut d))
    (right : ReferenceWindows.extract r' other choices = some (windows cut d)) :
    table r cut d script selected = table r' cut d other choices :=
  (table_eq closed first left).trans (table_eq closed second right).symm

/-- An intact redex at any current address gives the same four complete wire lists
    as the single-step observation on any other reference prefix. -/
theorem relocated_eq_default (closed : t.Closed)
    (first : Schedule.Steps (RefStep o) k (refInit A t) r)
    (second : Schedule.Steps (RefStep o') k' (refInit A' t) r')
    (fork : rootLookup A t id = some d) (owner : d.owner = cut ++ [.fn])
    (redex : subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0))))
    (legal : run (initial t) moves = some late) (intact : subtree late actual = subtree (initial t) cut) :
    table r cut d (moves ++ [actual]) (refs actual d moves.length) = defaultTable r' cut d := by
  have sameInput := RefState.source_of_steps closed second
  have extraction := default_extract closed first fork owner redex
  have other : ReferenceWindows.extract r' [cut] (refs cut d 0) = some (windows cut d) := by
    simpa [ReferenceWindows.extract,sameInput,RefState.source_of_steps closed first] using extraction
  exact independent closed first second (extract_relocated closed first fork owner redex legal intact) other

theorem disjoint_eq_default (closed : t.Closed)
    (first : Schedule.Steps (RefStep o) k (refInit A t) r)
    (second : Schedule.Steps (RefStep o') k' (refInit A' t) r')
    (fork : rootLookup A t id = some d) (owner : d.owner = cut ++ [.fn])
    (redex : subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0))))
    (apart : ∀ p ∈ moves, SourceDisjointHistory.Apart p cut) (legal : run (initial t) moves = some late) :
    table r cut d (moves ++ [cut]) (refs cut d moves.length) = defaultTable r' cut d :=
  relocated_eq_default closed first second fork owner redex legal (SourceDisjointHistory.run_subtree apart legal)

end S8S10.PortOrigin.IdentityForkSourceTable
