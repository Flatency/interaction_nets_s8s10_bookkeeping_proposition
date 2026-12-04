import S8S10.LampingRebasedExamples
import S8S10.LampingBindingExperiment

namespace S8S10.PortOrigin.LampingPortLevels

open Lamping AG AG.Readback
open Source (Addr)
open LampingBindingExperiment (FanTurn turns State)
open LampingContactReadings (Table)
open LampingProjection (encode direction)

variable {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
variable {g : Graph.Net signature N B W} {root : B}

abbrev Word := List FanTurn

def level : FanTurn → Nat
  | .write k _ | .read k _ => k

/-- Vary one native port at a time. On each sampled path the candidate
    level must occur exactly once, as a write of the corresponding arm. -/
def separates (paths : Bool → List Word) (k : Nat) : Bool :=
  [false,true].all fun arm => !(paths arm).isEmpty && (paths arm).all fun w =>
    decide (w.filter (fun turn => level turn == k) = [.write k arm])

private def unanimous : List Nat → Option Nat
  | [] => none
  | n :: ns => if ns.all (· == n) then some n else none

private theorem unanimous_iff : unanimous ns = some k ↔ k ∈ ns ∧ ∀ n ∈ ns, n = k := by
  cases ns with
  | nil => simp [unanimous]
  | cons n ns =>
    by_cases all : ∀ x ∈ ns, x = n
    · have pass : ns.all (· == n) = true := List.all_eq_true.mpr fun _ m => beq_iff_eq.mpr (all _ m)
      simp only [unanimous,pass,ite_true,Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨.head _,fun x mem => (List.mem_cons.mp mem).elim id (all x)⟩
      · exact fun h => h.2 _ (.head _)
    · have fail : ns.all (· == n) ≠ true := fun h => all (fun _ m => beq_iff_eq.mp (List.all_eq_true.mp h _ m))
      simp only [unanimous,if_neg fail,reduceCtorEq,false_iff]
      exact fun h => all (fun x m => (h.2 x (.tail _ m)).trans (h.2 n (.head _)).symm)

def identifyUsing (paths : Bool → List Word) (test : Nat → Bool) : Option Nat := do
  let first ← (paths false).head?
  unanimous ((first.map level).filter test)

def identify (paths : Bool → List Word) : Option Nat := identifyUsing paths (separates paths)

theorem separated {paths : Bool → List Word} (ok : separates paths k = true) (arm : Bool) :
    paths arm ≠ [] ∧ ∀ w ∈ paths arm, w.filter (fun turn => level turn == k) = [.write k arm] := by
  have mem : arm ∈ [false,true] := by cases arm <;> simp
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok arm mem)
  exact ⟨by simpa using h.1,fun w m => of_decide_eq_true (List.all_eq_true.mp h.2 w m)⟩

/-- The unique level is determined by the paths themselves. No list of
    candidate indices is an extra input to this test. -/
theorem identifyUsing_iff {paths : Bool → List Word} {test : Nat → Bool}
    (present : ∀ n, test n = true → paths false ≠ [] ∧ ∀ w ∈ paths false, n ∈ w.map level) :
    identifyUsing paths test = some k ↔ test k = true ∧ ∀ n, test n = true → n = k := by
  cases head : (paths false).head? with
  | none =>
    have empty := List.head?_eq_none_iff.mp head
    have absent : test k ≠ true := fun h => (present k h).1 empty
    simp [identifyUsing,empty,absent]
  | some w =>
    have candidates (n : Nat) :
        n ∈ (w.map level).filter test ↔ test n = true := by
      refine ⟨fun h => (List.mem_filter.mp h).2,?_⟩
      intro yes
      exact List.mem_filter.mpr ⟨(present n yes).2 w (List.mem_of_mem_head? head),yes⟩
    simp only [identifyUsing,head,bind,Option.bind_some,unanimous_iff,candidates]

theorem identify_iff : identify paths = some k ↔
    separates paths k = true ∧ ∀ n, separates paths n = true → n = k := by
  apply identifyUsing_iff
  intro n yes
  refine ⟨(separated yes false).1,fun w hw => ?_⟩
  have eq := (separated yes false).2 w hw
  have mem : FanTurn.write n false ∈ w.filter (fun a => level a == n) := eq ▸ .head _
  exact List.mem_map.mpr ⟨_,(List.mem_filter.mp mem).1,rfl⟩

section
variable [DecidableEq N] [DecidableEq B] [DecidableEq W]

/-- Validate the lexical loop and recover the full root paths to its
    binder and variable, including the outer dynamic call's fan turns. -/
def atBinding (tree : OccurrenceData.Tree g) (v owner : Addr) : Option (Word × Word) := do
  let _ ← LampingRootFanBindings.readLoop tree v owner
  let parent ← LampingBindingCursor.pathAt tree owner
  let leaf ← LampingBindingCursor.pathAt tree v
  return (turns g parent,turns g leaf)

theorem atBinding_iff (domain : ReadbackDomain g root) (matching : Matches g root (encode t)) :
    atBinding (OccurrenceData.readbackTree domain) v owner = some (left,right) ↔
      (∃ edges, LampingBindingCursor.LexicalLoop g root v owner edges) ∧
      ∃ parent leaf : RootAccess g root, accessWord g parent.val = owner.map direction ∧
        accessWord g leaf.val = v.map direction ∧ turns g parent.val = left ∧ turns g leaf.val = right := by
  constructor
  · intro read
    obtain ⟨es,loop,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨p,h,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨q,u,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨parent,hp,rfl⟩ := (LampingBindingCursor.path_iff domain matching).mp h
    obtain ⟨leaf,hq,rfl⟩ := (LampingBindingCursor.path_iff domain matching).mp u
    exact ⟨⟨_,(LampingRootFanBindings.readLoop_iff domain matching).mp loop⟩,parent,leaf,hp,hq,rfl,rfl⟩
  · rintro ⟨⟨es,loop⟩,parent,leaf,hp,hq,rfl,rfl⟩
    simp [atBinding,(LampingRootFanBindings.readLoop_iff domain matching).mpr loop,
      (LampingBindingCursor.path_iff domain matching).mpr ⟨parent,hp,rfl⟩,
      (LampingBindingCursor.path_iff domain matching).mpr ⟨leaf,hq,rfl⟩]

/-- Each source row groups binder paths for a positive arm; each column
    groups variable paths for a negative arm. An unresolved cell supplies
    no samples. An invalid proposed lexical wire fails the observation. -/
private def cells (xs : Table) := [false,true].flatMap fun i => [false,true].flatMap fun j =>
  ((xs i j).getD []).map fun (v,b) => (i,j,v,b)

private def sample (tree : OccurrenceData.Tree g) (entry : Bool × Bool × Addr × Addr) := do
  let (i,j,v,b) := entry
  let (parent,leaf) ← atBinding tree v b
  return (i,j,parent,leaf)

def positives (rows : List (Bool × Bool × Word × Word)) (i : Bool) :=
  rows.filterMap fun (row,_,p,_) => if row == i then some p else none

def negatives (rows : List (Bool × Bool × Word × Word)) (j : Bool) :=
  rows.filterMap fun (_,col,_,q) => if col == j then some q else none

def rowsAt (tree : OccurrenceData.Tree g) (xs : Table) := (cells xs).mapM (sample tree)

def inferLevels (tree : OccurrenceData.Tree g) (xs : Table) : Option (Nat × Nat) := do
  let rows ← rowsAt tree xs
  return (← identify (positives rows), ← identify (negatives rows))

private theorem map_member {α β : Type u} {x : α} {out : List β} {items : List α} {f : α → Option β}
    (ran : items.mapM f = some out) (mem : x ∈ items) :
    ∃ y ∈ out, f x = some y := by
  induction items generalizing out with
  | nil => cases mem
  | cons a as ih =>
    simp only [List.mapM_cons] at ran
    obtain ⟨b,atHead,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨bs,tail,eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨b,.head _,atHead⟩
    · obtain ⟨y,hy,hf⟩ := ih tail later
      exact ⟨y,.tail _ hy,hf⟩

private theorem map_all {α β : Type u} {items : List α} {out : List β} {f : α → Option β} {P : β → Prop}
    (ran : items.mapM f = some out) (keep : ∀ x ∈ items, ∀ y, f x = some y → P y) : ∀ y ∈ out, P y := by
  induction items generalizing out with
  | nil => cases ran; simp
  | cons a as ih =>
    simp only [List.mapM_cons] at ran
    obtain ⟨b,head,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨bs,tail,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact List.forall_mem_cons.mpr ⟨keep a (.head _) b head,ih tail (fun x hx => keep x (.tail _ hx))⟩

omit [DecidableEq N] [DecidableEq B] [DecidableEq W] in
theorem rowsAt_reads {tree : OccurrenceData.Tree g} (ran : rowsAt tree xs = some rows)
    (cell : xs x y = some ws) (wire : (v,b) ∈ ws) :
    ∃ p q, atBinding tree v b = some (p,q) := by
  have bit (a : Bool) : a ∈ [false,true] := by cases a <;> simp
  have input : (x,y,v,b) ∈ cells xs := List.mem_flatMap.mpr ⟨x,bit _,List.mem_flatMap.mpr
    ⟨y,bit _,List.mem_map.mpr ⟨(v,b),by simpa [cell] using wire,rfl⟩⟩⟩
  obtain ⟨_,_,out⟩ := map_member ran input
  obtain ⟨⟨p,q⟩,path,_⟩ := Option.bind_eq_some_iff.mp out
  exact ⟨p,q,path⟩

omit [DecidableEq N] [DecidableEq B] [DecidableEq W] in
theorem row_iff {tree : OccurrenceData.Tree g} (ran : rowsAt tree xs = some rows) :
    (x,y,p,q) ∈ rows ↔ ∃ ws v b, xs x y = some ws ∧ (v,b) ∈ ws ∧ atBinding tree v b = some (p,q) := by
  constructor
  · intro row
    have all := map_all (P := fun r => ∃ ws v b, xs r.1 r.2.1 = some ws ∧ (v,b) ∈ ws ∧
      atBinding tree v b = some r.2.2) ran
    apply all _ _ row
    rintro ⟨a,c,v,b⟩ h out read
    obtain ⟨_,_,inner⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,member⟩ := List.mem_flatMap.mp inner
    obtain ⟨⟨_,_⟩,hit,eq⟩ := List.mem_map.mp member
    cases eq
    obtain ⟨⟨_,_⟩,bound,eq⟩ := Option.bind_eq_some_iff.mp read
    cases eq
    cases cell : xs a c with
    | none => simp [cell] at hit
    | some ws => exact ⟨_,_,_,rfl,by simpa [cell] using hit,bound⟩
  · rintro ⟨ws,v,b,cell,wire,path⟩
    have bit (a : Bool) : a ∈ [false,true] := by cases a <;> simp
    have input : (x,y,v,b) ∈ cells xs := List.mem_flatMap.mpr ⟨x,bit _,List.mem_flatMap.mpr
      ⟨y,bit _,List.mem_map.mpr ⟨(v,b),by simpa [cell] using wire,rfl⟩⟩⟩
    obtain ⟨out,m,h⟩ := map_member ran input
    have eq : (x,y,p,q) = out := by simpa [sample,path] using h
    exact eq.symm ▸ m

omit [DecidableEq N] [DecidableEq B] [DecidableEq W] in
/-- A diagonal observation can establish equal indices when the path to
    each variable has the same fan turns as the path to its own binder.
    This condition can be tested on the graph before extracting any index. -/
theorem same_index_of_inherited_words (tree : OccurrenceData.Tree g)
    (result : inferLevels tree xs = some (i,j))
    (diagonal : ∀ x y ws, xs x y = some ws → ws ≠ [] → x = y)
    (inherits : ∀ x y ws v b p q, xs x y = some ws → (v,b) ∈ ws → atBinding tree v b = some (p,q) → p = q) :
    i = j := by
  obtain ⟨rows,ran,rest⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_,pos,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,neg,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have good : ∀ (r : Bool × Bool × Word × Word), r ∈ rows → r.1 = r.2.1 ∧ r.2.2.1 = r.2.2.2 := by
    refine map_all (P := fun r => r.1 = r.2.1 ∧ r.2.2.1 = r.2.2.2) ran ?_
    rintro ⟨x,y,v,b⟩ h row read
    obtain ⟨a,_,c⟩ := List.mem_flatMap.mp h
    obtain ⟨d,_,m⟩ := List.mem_flatMap.mp c
    obtain ⟨⟨v',b'⟩,hit,e⟩ := List.mem_map.mp m
    cases e
    obtain ⟨⟨p,q⟩,path,hrow⟩ := Option.bind_eq_some_iff.mp read
    cases hrow
    cases cell : xs x y with
    | none => simp [cell] at hit
    | some ws =>
      have mem : (v,b) ∈ ws := by simpa [cell] using hit
      exact ⟨diagonal _ _ _ cell (List.ne_nil_of_mem mem),inherits _ _ _ _ _ _ _ cell mem path⟩
  have same : positives rows = negatives rows := by
    funext b
    suffices h : ∀ rs, (∀ r ∈ rs, r.1 = r.2.1 ∧ r.2.2.1 = r.2.2.2) → positives rs b = negatives rs b from h _ good
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons r rs ih =>
      obtain ⟨x,y,p,q⟩ := r
      intro all
      obtain ⟨xy,pq⟩ : x = y ∧ p = q := all _ (.head _)
      subst y; subst q
      have tail := ih (fun _ h => all _ (.tail _ h))
      unfold positives negatives at tail ⊢
      simp only [List.filterMap_cons,tail]
  exact Option.some.inj ((same ▸ pos).symm.trans neg)

def Carries (g : Graph.Net AG.signature N B W) (root : B) (i j : Nat) (x y : Bool) (v b : Addr) : Prop :=
  (∃ edges, LampingBindingCursor.LexicalLoop g root v b edges) ∧
  ∃ parent leaf : RootAccess g root, accessWord g parent.val = b.map direction ∧ accessWord g leaf.val = v.map direction ∧
    (turns g parent.val).filter (fun t => level t == i) = [.write i x] ∧
    (turns g leaf.val).filter (fun t => level t == j) = [.write j y]

omit [DecidableEq N] [DecidableEq B] [DecidableEq W] in
private theorem turns_prefix (a b : List (AG.Endpoint g)) : turns g a <+: turns g (a ++ b) := by
  have pairs {α : Type} (pre post : List α) :
      pre.zip pre.tail <+: (pre ++ post).zip (pre ++ post).tail := by
    induction pre with
    | nil => simp
    | cons e es ih =>
      cases es with
      | nil => simp
      | cons f fs => exact List.cons_prefix_cons.mpr ⟨rfl,ih⟩
  exact (pairs a b).filterMap _

theorem binding_prefix (domain : ReadbackDomain g root) (matching : Matches g root (encode t))
    (read : atBinding (OccurrenceData.readbackTree domain) v owner = some (p,q)) : p <+: q := by
  obtain ⟨⟨es,l,b,_,_,_,_,_,lv,pb,parts,_⟩,parent,leaf,hp,hl,rfl,rfl⟩ :=
    (atBinding_iff domain matching).mp read
  cases matching.accessWord_injective (hp.trans pb.symm)
  cases matching.accessWord_injective (hl.trans lv.symm)
  rw [parts]
  exact turns_prefix _ _

omit [DecidableEq N] [DecidableEq B] [DecidableEq W] in
/-- Since the rooted binder access is a prefix of the full variable
    access, its write also occurs on the latter. Unequal native arms
    with an observed binding cannot be separated at the same level. -/
theorem supported (matching : Matches g root (encode t)) (h : Carries g root i j x y v b) :
    Patch.supports (decide (i = j)) x y = true := by
  apply (LampingFanRoutes.native_support ..).mpr
  apply (LampingFanRoutes.crosses_iff ..).mpr
  by_cases same : i = j
  · subst j
    right
    obtain ⟨⟨edges,l,p,_,_,_,_,_,lv,pb,part,_⟩,parent,leaf,hp,hl,left,right⟩ := h
    cases matching.accessWord_injective (hp.trans pb.symm)
    cases matching.accessWord_injective (hl.trans lv.symm)
    have inc := (turns_prefix (g := g) p.val edges).filter (fun e => level e == i)
    rw [← part,left,right] at inc
    have eq := List.mem_singleton.mp (inc.subset (List.mem_singleton_self _))
    exact FanTurn.write.inj eq |>.2
  · exact .inl same

theorem inferred_at_each_wire (domain : ReadbackDomain g root) (matching : Matches g root (encode t))
    (inferred : inferLevels (OccurrenceData.readbackTree domain) xs = some (i,j))
    (cell : xs x y = some ws) (wire : (v,b) ∈ ws) : Carries g root i j x y v b := by
  obtain ⟨rows,ran,rest⟩ := Option.bind_eq_some_iff.mp inferred
  obtain ⟨_,pos,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,neg,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have bit (z : Bool) : z ∈ [false,true] := by cases z <;> simp
  have mem : (x,y,v,b) ∈ cells xs := List.mem_flatMap.mpr ⟨x,bit _,List.mem_flatMap.mpr
    ⟨y,bit _,List.mem_map.mpr ⟨(v,b),by simpa [cell] using wire,rfl⟩⟩⟩
  obtain ⟨_,member,found⟩ := map_member ran mem
  obtain ⟨⟨p,q⟩,seen,eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  obtain ⟨loop,parent,leaf,atP,atQ,rfl,rfl⟩ := (atBinding_iff domain matching).mp seen
  refine ⟨loop,parent,leaf,atP,atQ,(separated (identify_iff.mp pos).1 x).2 _ ?_,
    (separated (identify_iff.mp neg).1 y).2 _ ?_⟩
  · exact List.mem_filterMap.mpr ⟨_,member,by simp⟩
  · exact List.mem_filterMap.mpr ⟨_,member,by simp⟩
end

def inspect (t : Term) (ct : t.Closed) (ps : List Addr) (xs : Table) : Option (Nat × Nat) :=
  match LampingBindingExperiment.run t ct ps with
  | none => none
  | some s =>
    letI := s.graph.nodeEquality
    letI := s.graph.wireEquality
    let dom := s.domain ((LampingProjection.index_scoped t 0).mpr ct)
    inferLevels (OccurrenceData.readbackTree dom) xs

/-- All arm assignments in a successful observation belong to the same
    reachable graph and the same finite source reduct. The source script
    produced by projection need not be the requested graph exposure list. -/
theorem inspect_sound (ct : t.Closed) (found : inspect t ct ps xs = some (i,j)) :
    ∃ target : ActualNet (Boundary (encode t)), ∃ moves u,
      AG.GraphReachable (ActualNet.initial (encode t)) target ∧
      FiniteSourceHistory.run (FiniteSourceHistory.initial t) moves = some u ∧
      Matches target.net (.inl ()) (encode u.erase) ∧
      ∀ x y ws v b, xs x y = some ws → (v,b) ∈ ws → Carries target.net (.inl ()) i j x y v b := by
  unfold inspect at found
  split at found
  · contradiction
  next s _ =>
    letI := s.graph.nodeEquality
    letI := s.graph.wireEquality
    obtain ⟨_,tr⟩ := s.reachable
    have closed := (LampingProjection.index_scoped t 0).mpr ct
    obtain ⟨v,red,_,matching⟩ := initial_trace_soundness _ closed _ _ tr
    have histories {a b} (r : Lambda.Betas a b) : ∃ ms, Lambda.BetaHistory ms a b := by
      induction r with
      | refl => exact ⟨[],.nil _⟩
      | cons step _ ih =>
        obtain ⟨p,fire⟩ := Lambda.beta_iff_betaAt.mp step
        obtain ⟨ms,tail⟩ := ih
        exact ⟨p :: ms,.cons fire tail⟩
    obtain ⟨_,history⟩ := histories red
    obtain ⟨u,ran,last⟩ := LampingProjection.replay_history history
      (congrArg LampingProjection.encode (FiniteSourceHistory.initial_erase t))
    have atTerm : Matches s.graph.graph.net (.inl ()) (encode u.erase) := last ▸ matching
    exact ⟨s.graph.graph,_,u,s.reachable,ran,atTerm,fun _ _ _ _ _ cell wire =>
      inferred_at_each_wire (s.domain closed) atTerm found cell wire⟩

theorem different_levels_of_crossing (ct : t.Closed) (found : inspect t ct ps xs = some (i,j))
    (off : x ≠ y) (cell : xs x y = some ws) (wire : (v,b) ∈ ws) : i ≠ j := by
  classical
  obtain ⟨_,_,_,_,_,atTerm,actual⟩ := inspect_sound ct found
  have h := supported atTerm (actual _ _ _ _ _ cell wire)
  rintro rfl
  simp [Patch.supports_ann,off] at h

/-- The independent demands from whole-net terminal soundness and from
    the projected lexical wire agree for any successful graph exposure
    at this contact, without fixing the actual numerical indices. -/
theorem missing_reference (adequate : ReferenceAdequate meaning o obs)
    (seen : LampingRebasedHistory.AtContact LampingReadingObstructions.MissingCrossing.source
      LampingReadingObstructions.MissingCrossing.contact 14 11 xs)
    (levels : inspect _ LampingReadingObstructions.MissingCrossing.closed ps xs = some (i,j)) :
    i ≠ j ∧ o LampingReadingObstructions.MissingCrossing.contact 14 11 = decide (i = j) := by
  obtain rfl := (LampingRebasedExamples.MissingCrossing.observed_iff rfl
    LampingReadingObstructions.MissingCrossing.named).mp seen
  have off := different_levels_of_crossing _ levels (by decide : false ≠ true)
    (x := false) (y := true) rfl (List.mem_cons_self)
  exact ⟨off,by simpa [off] using LampingReadingObstructions.MissingCrossing.adequate_requires_comm adequate⟩

theorem open_levels (path : Schedule.Steps (RefStep o) k Trace.openStart r) (early : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) (seen : LampingRebasedHistory.AtContact Source.openSource r p n xs)
    (levels : inspect _ OpenPlacementResult.closed ps xs = some (i,j)) : i ≠ j := by
  obtain rfl := (LampingRebasedExamples.Open.first path early live).mp seen
  exact different_levels_of_crossing _ levels (by decide : false ≠ true) rfl List.mem_cons_self

theorem repeated_levels (tree : OccurrenceData.Tree g)
    (path : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (name : ProducerBindingTransport.key r p n = some (LampingContactPrefixes.Repeated.key call))
    (seen : LampingRebasedHistory.AtContact RepeatedSource.source r p n xs)
    (levels : inferLevels tree xs = some (i,j))
    (inherits : ∀ x y ws v b a z, xs x y = some ws → (v,b) ∈ ws → atBinding tree v b = some (a,z) → a = z) :
    i = j := by
  refine same_index_of_inherited_words tree levels ?_ inherits
  intro x y ws cell occupied
  apply Classical.byContradiction
  intro off
  rcases (LampingRebasedExamples.Repeated.contact path name).mp seen with rfl | rfl <;>
    exact occupied (Option.some.inj (by simpa [LampingContactPrefixes.Repeated.coords,off] using cell.symm))

-- These checks run Flatency's executable exposure and graph reader.
-- Source tables for the indicated contacts are proved in LampingRebasedExamples.
#guard inspect Source.openSource OpenPlacementResult.closed LampingBindingExperiment.openSteps
  LampingContactPrefixes.Open.coords == some (0,1)
#guard [false,true].all fun call =>
  inspect RepeatedSource.source RepeatedCoverageFrontier.closed LampingBindingExperiment.repeatedSteps
    (LampingContactPrefixes.Repeated.coords (RepeatedLocalHistory.underLambda call)) == some (1,1)
#guard [false,true].all fun call =>
  let cut := RepeatedSource.innerAfter call
  let xs := LampingContactPrefixes.Repeated.coords cut
  [ [[],cut,cut], LampingBindingExperiment.repeatedSteps ++ [cut] ].all fun ps =>
    inspect RepeatedSource.source RepeatedCoverageFrontier.closed ps xs == some (1,1)
#guard [false,true].all fun rev =>
  inspect LampingReadingObstructions.MissingCrossing.source LampingReadingObstructions.MissingCrossing.closed
    (((LampingRebasedExamples.MissingCrossing.order rev).map LampingProjection.address) ++ [[]])
    LampingForkSourceSquare.cells == some (2,1)
#guard (inspect LampingReadingObstructions.ErasedArgument.source LampingReadingObstructions.ErasedArgument.closed
  [[]] LampingForkSourceSquare.cells).isNone

end S8S10.PortOrigin.LampingPortLevels
