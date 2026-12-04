import S8S10.SurvivingMarkedWires

namespace S8S10.PortOrigin.SurvivingMarkedWires

open Source (Addr subtermAt binderAt)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)
open FiniteSourceHistory (Reach initial run)
open Development (Marked Mark)
open VariablePortReference (Ports owner)

private def Use : Marked → Mark → Nat → Prop
  | .var m j,x,k => m = x ∧ j = k
  | .lam _ s,x,k => Use s x (k+1)
  | .app _ f a,x,k => Use f x k ∨ Use a x k

private def Here (x b : Mark) : Marked → Prop
  | .lam m s => m = b ∧ Use s x 0
  | _ => False

private def AnyNode (P : Marked → Prop) : Marked → Prop
  | .var m k => P (.var m k)
  | .lam m s => P (.lam m s) ∨ AnyNode P s
  | .app m f a => P (.app m f a) ∨ AnyNode P f ∨ AnyNode P a

private theorem use_iff : Use s x k ↔ ∃ p, markAt s p = some x ∧
    subtermAt s.erase p = some (.var (k + p.count .body)) := by
  induction s generalizing k with
  | var m j =>
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨[],rfl,by simp [subtermAt,Marked.erase]⟩
    · rintro ⟨p,atX,leaf⟩
      cases p with
      | nil => exact ⟨Option.some.inj atX,by simpa [Marked.erase,subtermAt] using leaf⟩
      | cons d p => cases d <;> cases atX
  | lam m s ih =>
    rw [Use,ih]
    constructor
    · rintro ⟨p,atX,leaf⟩
      exact ⟨.body :: p,atX,by simpa [Marked.erase,subtermAt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using leaf⟩
    · rintro ⟨p,atX,leaf⟩
      cases p with
      | nil => cases leaf
      | cons d p =>
        cases d <;> try contradiction
        exact ⟨p,atX,by simpa [Marked.erase,subtermAt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using leaf⟩
  | app m f a hf ha =>
    rw [Use,hf,ha]
    constructor
    · rintro (⟨p,atX,leaf⟩ | ⟨p,atX,leaf⟩)
      · exact ⟨.fn :: p,atX,by simpa [Marked.erase,subtermAt] using leaf⟩
      · exact ⟨.arg :: p,atX,by simpa [Marked.erase,subtermAt] using leaf⟩
    · rintro ⟨p,atX,leaf⟩
      cases p with
      | nil => cases leaf
      | cons d p =>
        cases d with
        | body => cases atX
        | fn => exact .inl ⟨p,atX,by simpa [Marked.erase,subtermAt] using leaf⟩
        | arg => exact .inr ⟨p,atX,by simpa [Marked.erase,subtermAt] using leaf⟩

private theorem any_iff : AnyNode P s ↔ ∃ p u, subtree s p = some u ∧ P u := by
  induction s with
  | var m k =>
    constructor
    · exact fun h => ⟨[],_,rfl,h⟩
    · rintro ⟨p,u,found,h⟩
      cases p with
      | nil => cases found; exact h
      | cons d p => cases d <;> cases found
  | lam m s ih =>
    rw [AnyNode,ih]
    constructor
    · rintro (h | ⟨p,u,found,h⟩)
      · exact ⟨[],_,rfl,h⟩
      · exact ⟨.body::p,u,found,h⟩
    · rintro ⟨p,u,found,h⟩
      cases p with
      | nil => cases found; exact .inl h
      | cons d p =>
        cases d with
        | body => exact .inr ⟨p,u,found,h⟩
        | fn | arg => cases found
  | app m f a hf ha =>
    rw [AnyNode,hf,ha]
    constructor
    · rintro (h | ⟨p,u,found,h⟩ | ⟨p,u,found,h⟩)
      · exact ⟨[],_,rfl,h⟩
      · exact ⟨.fn::p,u,found,h⟩
      · exact ⟨.arg::p,u,found,h⟩
    · rintro ⟨p,u,found,h⟩
      cases p with
      | nil => cases found; exact .inl h
      | cons d p =>
        cases d with
        | body => cases found
        | fn => exact .inr (.inl ⟨p,u,found,h⟩)
        | arg => exact .inr (.inr ⟨p,u,found,h⟩)

private theorem split_wire : Wire e s x b ↔ AnyNode (Here x b) s ∨ ∃ k, Use s x k ∧ e k = some b := by
  induction s generalizing e with
  | var m k => simp [Wire,AnyNode,Here,Use,and_assoc]
  | lam m s ih =>
    rw [Wire,ih,AnyNode]
    constructor
    · rintro (inside | ⟨k,atUse,bound⟩)
      · exact .inl (.inr inside)
      · cases k with
        | zero => exact .inl (.inl ⟨Option.some.inj bound,atUse⟩)
        | succ k => exact .inr ⟨k,atUse,bound⟩
    · rintro ((⟨hit,atUse⟩ | inside) | ⟨k,atUse,bound⟩)
      · exact .inr ⟨0,atUse,congrArg some hit⟩
      · exact .inl inside
      · exact .inr ⟨k+1,atUse,bound⟩
  | app m f a hf ha =>
    simp only [Wire,hf,ha,AnyNode,Here,false_or,Use]
    grind

theorem wire_iff_owner (ran : run (initial t) ps = some s) :
    Wire (fun _ => none) s x b ↔ owner s x = some b := by
  rw [VariablePortReference.owner_iff ran,split_wire]
  simp only [reduceCtorEq,and_false,exists_false,or_false,any_iff]
  constructor
  · rintro ⟨a,obj,found,pair⟩
    cases obj with
    | var | app => cases pair
    | lam l body =>
      obtain ⟨rfl,use⟩ := pair
      obtain ⟨p,atX,atV⟩ := use_iff.mp use
      have atLam : subtermAt s.erase a = some (.lam body.erase) := by
        rw [CompiledIdentityWindows.erased_subtree,found]; rfl
      have bind := Source.binderAt_of_body_index atLam (by simpa using atV)
      exact ⟨a ++ .body :: p,a,(DynamicBinderPorts.under found _).trans atX,
        by simpa using (DynamicBinderPorts.under found []),bind⟩
  · rintro ⟨v,a,atX,atB,bind⟩
    obtain ⟨body,p,rfl,atLam,leaf⟩ := LexicalSubterm.binder_iff.mp bind
    rw [CompiledIdentityWindows.erased_subtree,Option.map_eq_some_iff] at atLam
    obtain ⟨obj,found,shape⟩ := atLam
    cases obj with
    | var | app => cases shape
    | lam m actual =>
      cases shape
      refine ⟨a,_,found,?_,use_iff.mpr ⟨p,?_,by simpa using leaf⟩⟩
      · exact Option.some.inj ((by simpa using (DynamicBinderPorts.under found []) : markAt s a = some m).symm.trans atB)
      · exact (DynamicBinderPorts.under found _).symm.trans atX

open SourceMarkWords (words code Free)
open VariablePortReference (observe? observe Covers)

/-- Both histories use the same source input but the position of the surviving
    variable, its owner's position, and intervening reductions are unrestricted. -/
theorem owner_back (ran : run (initial t) ps = some s) (later : Reach s u)
    (safe : Safe (words s) (code x)) (edge : owner u x = some b) : owner s x = some b := by
  obtain ⟨qs,runs⟩ := later.exists_run
  have full : run (initial t) (ps ++ qs) = some u := by simp [FiniteSourceHistory.run_append,ran,runs]
  apply (wire_iff_owner ran).mp
  exact reach_back later (SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran)
    (SourceMarkWords.initial_free _)) safe ((wire_iff_owner full).mpr edge)

def Protected (p : Ports) (s : Marked) := ∀ x ∈ p.all, Safe (words s) (code x)

theorem protected_of_present (ran : run (initial t) ps = some s)
    (present : ∀ x ∈ p.all, code x ∈ words s) : Protected p s := fun x h =>
  safe_here (SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)) (present x h)

theorem protected_of_report (ran : run (initial t) ps = some s) (seen : observe? p s = some rows) :
    Protected p s := by
  apply protected_of_present ran
  intro x h
  obtain ⟨b,bind⟩ := Option.isSome_iff_exists.mp ((VariablePortReference.observed seen).1 x h)
  obtain ⟨_,_,leaf,_,_⟩ := (VariablePortReference.owner_iff ran).mp bind
  exact SourceMarkWords.word_mem leaf

theorem Protected.advance (ok : Protected p s) (free : Free (words s)) (leg : Reach s u) : Protected p u := by
  induction leg with
  | refl => exact ok
  | cons fire _ ih => exact ih (fun x h => (ok x h).advance fire free) ((SourceMarkWords.step_expansion fire free).free free)

private theorem filterMap_same (xs : List α) (eq : ∀ x ∈ xs, f x = g x) :
    xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons,eq x (.head _),ih (fun y h => eq y (.tail _ h))]

theorem observe_congr {p : Ports} (same : ∀ x ∈ p.all, owner s x = owner u x) : observe? p s = observe? p u := by
  have eqList {xs : List Mark} (inside : ∀ x ∈ xs, x ∈ p.all) :
      (xs.all fun x => (owner s x).isSome) = (xs.all fun x => (owner u x).isSome) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.all_cons,same x (inside x (.head _)),ih (fun y h => inside y (.tail _ h))]
  have cells : VariablePortReference.observe p s = VariablePortReference.observe p u := by
    funext i j
    apply congrArg some
    apply filterMap_same
    intro x h
    rw [same x (p.mem_all_positive h)]
  simp only [observe?,eqList (xs := p.all) (fun _ => id),cells]

/-- After all four arms have been identified, every successful later read has
    exactly the old wire lists. Missing or erased variables are never reported
    as empty cells. No normalization or disjointness assumption on the suffix. -/
theorem report_back (ran : run (initial t) ps = some s) (ok : Protected p s)
    (leg : Reach s u) (seen : observe? p u = some rows) : observe? p s = some rows := by
  obtain ⟨cover,rfl⟩ := VariablePortReference.observed seen
  have same (x) (h : x ∈ p.all) : owner s x = owner u x := by
    obtain ⟨b,edge⟩ := Option.isSome_iff_exists.mp (cover x h)
    exact (owner_back ran leg (ok x h) edge).trans edge.symm
  exact (observe_congr same).trans seen

theorem branches (ran : run (initial t) ps = some s) (ok : Protected p s)
    (left : Reach s u) (right : Reach s v) (one : observe? p u = some rows)
    (two : observe? p v = some other) : rows = other :=
  Option.some.inj ((report_back ran ok left one).symm.trans (report_back ran ok right two))

/-- A single actual Lamping graph at a finite complete-family checkpoint
    validates all still-observable continuations. The continuations themselves
    are arbitrary finite beta histories, including incomplete family developments. -/
theorem graph_for_continuations (ct : t.Closed) (family : RepresentativePortReplay.FamilyScript t ps)
    (ran : run (initial t) ps = some s) (ok : Protected p s) :
    ∃ g : Lamping.AG.ActualNet (Lamping.AG.Boundary (LampingProjection.encode t)),
      Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (LampingProjection.encode t)) g ∧
      ∀ {u rows}, Reach s u → observe? p u = some rows →
        ∀ i j x b, (∃ es, rows i j = some es ∧ (x,b) ∈ es) ↔ p.contains i j x ∧
          ∃ v a, markAt s v = some x ∧ markAt s a = some b ∧ LampingProjection.AccessBinds g.net (.inl ()) v a := by
  obtain ⟨g,reach,wires⟩ := VariablePortReference.graph_replay ct family ran p
  refine ⟨g,reach,?_⟩
  intro u rows leg seen i j x b
  obtain ⟨_,rfl⟩ := VariablePortReference.observed (report_back ran ok leg seen)
  simpa [VariablePortReference.observe] using wires i j x b

end S8S10.PortOrigin.SurvivingMarkedWires
