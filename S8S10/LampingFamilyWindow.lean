import S8S10.LampingCurrentFamily
import S8S10.LampingForkIncidence
import S8S10.SourceDisjointHistory
import S8S10.SourceHistoryPrefix
import Lamping.Lambda.ArgumentCommutation

namespace S8S10.PortOrigin.LampingFamilyWindow

open Lamping
open Source (Addr binderAt subtermAt)
open Development (Marked)
open FiniteSourceHistory (initial run step)
open RepeatedLocalHistory (subtree)
open SourceDisjointHistory (Apart)
open LampingProjection (encode address direction FamilyAccess AccessBinds)

/-- The selected source beta is inside the observation region. Other
    members of the same physical fibre must lie outside the entire region.
    This can be tested before either source or graph contraction. -/
def Isolated (members : List Lambda.Path) (region cut : Addr) : Prop :=
  cut.map direction ∈ members ∧ (∃ tail, cut = region ++ tail) ∧
    ∀ q ∈ members, q = cut.map direction ∨ Lambda.DisjointPositions (region.map direction) q

instance (members : List Lambda.Path) (region cut : Addr) : Decidable (Isolated members region cut) :=
  decidable_of_iff (cut.map direction ∈ members ∧ region <+: cut ∧
    ∀ q ∈ members, q = cut.map direction ∨ (¬ region.map direction <+: q) ∧ ¬ q <+: region.map direction)
    (by simp only [Isolated,Lambda.DisjointPositions,List.IsPrefix,eq_comm])

private theorem forth (p : Lambda.Path) : (address p).map direction = p := by
  induction p with
  | nil => rfl
  | cons d p ih => cases d <;> exact congrArg (_ :: ·) ih

private theorem apart_address (h : Lambda.DisjointPositions (region.map direction) p) :
    Apart (address p) region := by
  constructor
  · rintro ⟨tail,eq⟩
    apply h.2
    exact ⟨tail.map direction,by simpa [List.map_append,forth] using (congrArg (List.map direction) eq).symm⟩
  · rintro ⟨tail,eq⟩
    apply h.1
    exact ⟨tail.map direction,by simpa [List.map_append,forth] using (congrArg (List.map direction) eq).symm⟩

/-- Pull one selected contraction out of the upstream parallel step and
    replay the actual remaining paths on the marked S8S10 source tree.
    The resulting subtree equality includes every copy mark. -/
theorem factor (parallel : Lambda.ParallelStep members (encode s.erase) dst)
    (valid : ∀ p ∈ members, p ∈ Lambda.redexPositions (encode s.erase))
    (regionOk : Isolated members region cut) (fire : step s cut = some u) :
    ∃ moves whole, (∀ p ∈ moves, Apart p region) ∧ run u moves = some whole ∧
      encode whole.erase = dst ∧ subtree whole region = subtree u region := by
  have beta := LampingProjection.beta_at fire
  let r : Lambda.RedexOcc (encode s.erase) := ⟨cut.map direction,beta.redex⟩
  obtain ⟨member,⟨tail,inside⟩,outside⟩ := regionOk
  have contained : ∃ q, r.val = region.map direction ++ q := by
    exact ⟨tail.map direction,by simp [r,inside]⟩
  obtain ⟨_,head,rest,_,away⟩ := parallel.selected_factor_apart r member contained
    (fun p hp => (Lambda.mem_redexPositions _ _).mp (valid p hp)) (fun p hp => outside p.val hp)
  obtain ⟨whole,ran,last⟩ := LampingProjection.replay_history rest.derivation.valid (beta.unique head)
  have disjoint : ∀ p ∈ rest.paths.map address, Apart p region := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact apart_address (away q hq)
  exact ⟨_,whole,disjoint,ran,last,SourceDisjointHistory.run_subtree disjoint ran⟩

private theorem binder_same {a b : Term} (same : subtermAt a v = subtermAt b v) :
    binderAt a v = some owner ↔ binderAt b v = some owner := by
  have forward {x y : Term} (atV : subtermAt x v = subtermAt y v) (bound : binderAt x v = some owner) :
      binderAt y v = some owner := by
    obtain ⟨body,q,split,lam,var⟩ := LexicalSubterm.binder_iff.mp bound
    have src : subtermAt x v = some (.var (q.count .body)) := by
      rw [split,LampingProjection.descend lam]
      exact var
    exact (LampingProjection.variable_owner (atV.symm.trans src)).mpr ⟨q,split,rfl⟩
  exact ⟨forward same,forward same.symm⟩

private theorem part_after (fire : step s cut = some u) (inside : ∃ tail, cut = region ++ tail) :
    ∃ part, subtree u region = some part := by
  obtain ⟨suffix,eq⟩ := inside
  obtain ⟨body,arg,lookup,_⟩ := LampingProjection.beta_at fire
  have atDst := (LampingProjection.beta_at fire).contract_lookup lookup
  rw [eq,List.map_append,Lambda.subtermAt_append] at atDst
  obtain ⟨_,found,_⟩ := Option.bind_eq_some_iff.mp atDst
  rw [LampingProjection.lookup,CompiledIdentityWindows.erased_subtree] at found
  cases here : subtree u region with
  | none => simp [here] at found
  | some part => exact ⟨part,rfl⟩

private theorem mark_same (here : subtree s region = some part)
    (other : subtree u region = some part) (v : Addr) :
    RepeatedSource.markAt s (region ++ v) = RepeatedSource.markAt u (region ++ v) :=
  (DynamicBinderPorts.under here v).trans (DynamicBinderPorts.under other v).symm

variable {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
  (g : Graph.Net AG.signature N B W) (root : B)

/-- The variable lies in the observed region. Its proposed owner is
    unrestricted and can be an enclosing binder outside the region. -/
def BindsIn (s : Marked) (region : Addr) : Prop :=
  ∀ v b, AccessBinds g root (region ++ v) b ↔ binderAt s.erase (region ++ v) = some b

theorem binds_of_subtree (matching : AG.Matches g root (encode whole.erase))
    (here : subtree u region = some part) (same : subtree whole region = subtree u region) :
    BindsIn g root u region := by
  intro v b
  rw [LampingProjection.accessBinds_iff _ _ matching]
  have hs : subtermAt u.erase region = some part.erase := by
    rw [CompiledIdentityWindows.erased_subtree,here]; rfl
  have ht : subtermAt whole.erase region = some part.erase := by
    rw [CompiledIdentityWindows.erased_subtree,same,here]; rfl
  exact binder_same ((LampingProjection.descend ht v).trans (LampingProjection.descend hs v).symm)

/-- Rebase internal lexical addresses when a source history moves a
    marked subtree. Identity of the dynamic event is established by the
    caller before using this purely lexical transport. -/
theorem rebase (seen : BindsIn g root u old) (left : subtree u old = some part)
    (right : subtree z newBase = some part) :
    AccessBinds g root (old ++ v) (old ++ b) ↔ binderAt z.erase (newBase ++ v) = some (newBase ++ b) := by
  have termL : subtermAt u.erase old = some part.erase := by rw [CompiledIdentityWindows.erased_subtree,left]; rfl
  have termR : subtermAt z.erase newBase = some part.erase := by rw [CompiledIdentityWindows.erased_subtree,right]; rfl
  rw [seen,LexicalSubterm.under_iff termL,LexicalSubterm.under_iff termR]

/-- Both immediate-parent queries and the access test in the four-port
    observation survive replacement of a source endpoint by the whole
    developed family. This includes empty cells and incorrect proposals. -/
theorem cells_of_subtree (here : subtree u region = some part)
    (same : subtree whole region = subtree u region) (v b : Addr) :
    LampingForkIncidence.Cell g root s whole r p n i j (region ++ v) (region ++ b) ↔
      LampingForkIncidence.Cell g root s u r p n i j (region ++ v) (region ++ b) := by
  simp only [LampingForkIncidence.Cell,LampingForkIncidence.Wire,SourceEventOrigins.read,
    mark_same (same.trans here) here]

/-- A single reachable Lamping beta serves every locally isolated member
    of its computed fibre, including members with different surrounding
    binders. The source prefix is a replay of the same prior history. -/
theorem realize (ct : t.Closed) (past : Lambda.ParallelHistory (encode t) (encode s.erase))
    (complete : Lambda.CompleteDerivation past)
    (legal : run (initial t) (past.derivation.paths.map address) = some s)
    (chosen : Lambda.RedexOcc (encode s.erase)) :
    ∃ members before after_, LampingProjection.familyAt (encode t) past.derivation.paths chosen.val = some members ∧
      FamilyAccess (encode t) (encode s.erase) (Lambda.Marked.mark members (encode s.erase)).dev.erase
        members before after_ ∧
      ∀ {region cut u}, Isolated members region cut → step s cut = some u →
        ∃ moves whole, (∀ p ∈ moves, Apart p region) ∧ run u moves = some whole ∧
          FiniteSourceHistory.Reach (initial t) whole ∧ subtree whole region = subtree u region ∧
          AG.Matches after_.net (.inl ()) (encode whole.erase) ∧
          BindsIn after_.net (.inl ()) u region := by
  obtain ⟨members,before,after_,computed,stage⟩ := LampingProjection.realize_current
    ((LampingProjection.index_scoped t 0).mpr ct) past complete chosen
  obtain ⟨_,ans,valid,_⟩ := LampingProjection.familyAt_spec past chosen
  cases Option.some.inj (computed.symm.trans ans)
  refine ⟨members,before,after_,computed,stage,?_⟩
  intro region cut u regionOk fire
  obtain ⟨moves,whole,away,ran,endpoint,same⟩ :=
    factor (LampingProjection.developSelection members (encode s.erase)) valid regionOk fire
  have matching := endpoint.symm ▸ stage.after_matches
  have joined : run (initial t) (past.derivation.paths.map address ++ cut :: moves) = some whole := by
    rw [FiniteSourceHistory.run_append,legal]
    simpa [run,fire] using ran
  obtain ⟨_,here⟩ := part_after fire regionOk.2.1
  exact ⟨moves,whole,away,ran,FiniteSourceHistory.reach_of_run joined,same,matching,
    binds_of_subtree _ _ matching here same⟩

/-- Identify a node copied by this substitution using only its two input
    occurrences. This also applies to a copied lambda or a free variable. -/
def CopiedAt (s : Marked) (cut pos : Addr) : Prop :=
  ∃ am lm body arg v q x y, subtree s cut = some (.app am (.lam lm body) arg) ∧
    subtermAt body.erase v = some (.var (v.count .body)) ∧
    RepeatedSource.markAt body v = some x ∧ RepeatedSource.markAt arg q = some y ∧
    pos = cut ++ (v ++ q)

private theorem parents_same (hs : FiniteSourceHistory.Reach (initial t) s)
    (hl : FiniteSourceHistory.Reach (initial t) late)
    (fixed : subtree late cut = subtree s cut)
    (fire : step s cut = some u) (later : step late cut = some z) (copy : CopiedAt s cut pos) :
    SourceEventOrigins.read late z pos = SourceEventOrigins.read s u pos := by
  obtain ⟨_,_,_,_,_,_,_,_,redex,bound,hx,hy,rfl⟩ := copy
  exact (SourceEventOrigins.copied hl later (fixed.trans redex) bound hx hy).trans
    (SourceEventOrigins.copied hs fire redex bound hx hy).symm

/-- Delay the event by an arbitrary legal script outside the protected
    region, even when that script is not a sequence of complete families.
    Keep the same physical graph witness. No equality of the two source
    scripts, pins, keys, or binding observations is required. -/
theorem delay (history : run (initial t) prior = some s) (fire : step s cut = some u)
    (inside : ∃ tail, cut = region ++ tail) (observed : BindsIn g root u region)
    (ran : run s moves = some late) (away : ∀ p ∈ moves, Apart p region) :
    ∃ z, step late cut = some z ∧ run u moves = some z ∧ BindsIn g root z region ∧
      (∀ pos, CopiedAt s cut pos → SourceEventOrigins.read late z pos = SourceEventOrigins.read s u pos) ∧
      ∀ {r p n i j v b}, CopiedAt s cut v → CopiedAt s cut b →
        (LampingForkIncidence.Cell g root late z r p n i j v b ↔
          LampingForkIncidence.Cell g root s u r p n i j v b) := by
  obtain ⟨suffix,atCut⟩ := inside
  have contains : region <+: cut := ⟨suffix,atCut.symm⟩
  have apart : ∀ p ∈ moves, Apart p cut := by
    intro p mem
    have h := away p mem
    exact ⟨fun hp => (List.prefix_or_prefix_of_prefix hp contains).elim h.1 h.2,
      fun hp => h.2 (contains.trans hp)⟩
  obtain ⟨z,replayed,last⟩ := SourceDisjointHistory.run_exchange apart ran fire
  have full : run (initial t) (prior ++ moves) = some late := by
    rw [FiniteSourceHistory.run_append,history]; exact ran
  have parents := fun pos (h : CopiedAt s cut pos) => parents_same (FiniteSourceHistory.reach_of_run history)
    (FiniteSourceHistory.reach_of_run full) (SourceDisjointHistory.run_subtree apart ran) fire last h
  refine ⟨z,last,replayed,?_,parents,?_⟩
  · obtain ⟨part,here⟩ := part_after fire ⟨suffix,atCut⟩
    have same := (SourceDisjointHistory.run_subtree away replayed).trans here
    have atU : subtermAt u.erase region = some part.erase := by rw [CompiledIdentityWindows.erased_subtree,here]; rfl
    have atZ : subtermAt z.erase region = some part.erase := by rw [CompiledIdentityWindows.erased_subtree,same]; rfl
    exact fun v b => (observed v b).trans (binder_same
      ((LampingProjection.descend atU v).trans (LampingProjection.descend atZ v).symm))
  · intro r p n i j v b varCopy lamCopy
    simp only [LampingForkIncidence.Cell,LampingForkIncidence.Wire,parents v varCopy,parents b lamCopy]

/-- Specialize a computed family after the first source beta. Reuse a
    single physical successor for every isolated region and every legal
    source delay outside it, including a delay that takes another copy. -/
theorem after_root (ct : t.Closed) (first : step (initial t) [] = some s)
    (atChosen : (step s chosen).isSome = true)
    (family : LampingProjection.familyAt (encode t) [[]] (chosen.map direction) = some members) :
    ∃ before after_, FamilyAccess (encode t) (encode s.erase)
      (Lambda.Marked.mark members (encode s.erase)).dev.erase members before after_ ∧
      ∀ {region cut moves late}, Isolated members region cut → (step s cut).isSome = true →
        run s moves = some late → (∀ p ∈ moves, Apart p region) →
        ∃ z, step late cut = some z ∧ BindsIn after_.net (.inl ()) z region := by
  obtain ⟨_,atChosen⟩ := Option.isSome_iff_exists.mp atChosen
  have outer := LampingProjection.beta_at first
  rw [FiniteSourceHistory.initial_erase] at outer
  let past := Lambda.ParallelHistory.single (Lambda.singleContraction outer)
  have history : run (initial t) (past.derivation.paths.map address) = some s := by
    change run (initial t) [[]] = some s
    simp [run,first]
  obtain ⟨ps,before,after_,found,stage,locality⟩ := realize ct past
    (.step (.nil _) (LampingProjection.initial_family outer)) history
    ⟨chosen.map direction,(LampingProjection.beta_at atChosen).redex⟩
  obtain rfl := Option.some.inj (found.symm.trans family)
  refine ⟨before,after_,stage,?_⟩
  intro region cut moves late isolated enabled ran apart
  obtain ⟨_,fire⟩ := Option.isSome_iff_exists.mp enabled
  obtain ⟨_,_,_,_,_,_,_,binding⟩ := locality isolated fire
  obtain ⟨z,last,_,seen,_⟩ := delay _ _ history fire isolated.2.1 binding ran apart
  exact ⟨z,last,seen⟩

end S8S10.PortOrigin.LampingFamilyWindow
