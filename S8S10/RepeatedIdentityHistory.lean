import S8S10.RepeatedBinderHistory

namespace S8S10.PortOrigin.RepeatedIdentityHistory

open Development (Mark Marked)
open Source (Addr)
open RepeatedSource (initial inputI)
open RepeatedRecognition (sourceKey)
open RepeatedBinderHistory (Window outerKey)
open RepeatedLocalHistory (subtree)
open FiniteSourceHistory (Reach step run log addresses)

abbrev positive := RepeatedBinderHistory.positive
def inputBinder : Mark := ⟨inputI, []⟩
def inputBody : Mark := ⟨inputI ++ [.body], []⟩

/-- Look only at the lambda constructor and its complete insertion mark. -/
def shellWindow (s : Marked) (request : Mark) : Option Window :=
  (addresses s).findSome? fun p => do
    let some t@(.lam m _) := subtree s p | none
    guard (m == Lineage.inserted request inputBinder)
    return ⟨p, t⟩

theorem shell_at_path (found : shellWindow s request = some w) :
    w.atPath ∈ addresses s ∧ subtree s w.atPath = some w.term ∧
    ∃ b, w.term = .lam (Lineage.inserted request inputBinder) b := by
  obtain ⟨p, mem, hit⟩ := List.exists_of_findSome?_eq_some found
  cases hs : subtree s p with
  | none => simp [hs] at hit
  | some t =>
    cases t with
    | var m k => simp [hs] at hit
    | app m f a => simp [hs] at hit
    | lam m b =>
      by_cases hm : m = Lineage.inserted request inputBinder
      · have eq : (⟨p, .lam m b⟩ : Window) = w := by simpa [hs, hm, guard] using hit
        exact eq ▸ ⟨mem, hs, ⟨b, by rw [hm]⟩⟩
      · simp [hs, hm, guard, failure] at hit

/-- Save the post-state of a beta contraction of the original outer parents. -/
def outerResult (s : Marked) (cut : Addr) (t : Marked) : Option Marked :=
  if sourceKey s cut = some outerKey then some t else none

def window (moves : List Addr) (request : Mark) : Option Window := do
  let results ← log outerResult initial moves
  results.findSome? (shellWindow · request)

def Exposes (moves : List Addr) : Prop :=
  ∀ i, (window moves (positive i)).isSome = true

/-- Factor the supplied legal script around the step that yielded this shell. -/
theorem window_event (found : window moves request = some w) :
    ∃ pre cut post s t final, moves = pre ++ cut :: post ∧
      run initial pre = some s ∧ step s cut = some t ∧ run initial moves = some final ∧
      sourceKey s cut = some outerKey ∧ shellWindow t request = some w := by
  cases hl : log outerResult initial moves with
  | none => simp [window, hl] at found
  | some saved =>
    obtain ⟨u, hu, shell⟩ := List.exists_of_findSome?_eq_some
      (show saved.findSome? (shellWindow · request) = some w by simpa [window, hl] using found)
    obtain ⟨pre,cut,post,s,t,eq,hr,hs,out⟩ := (FiniteSourceHistory.mem_log_iff hl).mp hu
    have legal := FiniteSourceHistory.log_legal (emit := outerResult) moves initial
    rw [hl] at legal
    obtain ⟨final, total⟩ := Option.isSome_iff_exists.mp legal.symm
    unfold outerResult at out
    split at out
    · cases out
      exact ⟨pre,cut,post,s,_,final,eq,hr,hs,total,by assumption,shell⟩
    · contradiction

/-- Ordinary replay exposes the two copies exactly when the outer beta yields
    a lambda with the requested mark for each call. Its body is unrestricted. -/
theorem exposes_iff_events : Exposes moves ↔
    (∃ final, run initial moves = some final) ∧ ∀ i, ∃ pre cut post s t p b,
      moves = pre ++ cut :: post ∧ run initial pre = some s ∧ step s cut = some t ∧
      sourceKey s cut = some outerKey ∧ p ∈ addresses t ∧
      subtree t p = some (.lam (Lineage.inserted (positive i) inputBinder) b) := by
  constructor
  · intro seen
    have event (i : Bool) := window_event (Option.some_get (seen i)).symm
    obtain ⟨_,_,_,_,_,final,_,_,_,total,_⟩ := event false
    refine ⟨⟨final,total⟩, fun i => ?_⟩
    obtain ⟨pre,cut,post,s,t,_,eq,hr,hs,_,key,found⟩ := event i
    obtain ⟨mem,ht,b,body⟩ := shell_at_path found
    exact ⟨pre,cut,post,s,t,_,b,eq,hr,hs,key,mem,ht.trans (congrArg some body)⟩
  · rintro ⟨⟨final,total⟩, events⟩ i
    obtain ⟨pre,cut,post,s,t,p,b,eq,hr,hs,key,mem,ht⟩ := events i
    have legal := FiniteSourceHistory.log_legal (emit := outerResult) moves initial
    rw [total] at legal
    obtain ⟨results,hl⟩ := Option.isSome_iff_exists.mp legal
    have saved : t ∈ results := (FiniteSourceHistory.mem_log_iff hl).mpr
      ⟨pre,cut,post,s,t,eq,hr,hs,by simp [outerResult,key]⟩
    simp only [window, hl]
    apply List.findSome?_isSome_iff.mpr
    refine ⟨t, saved, List.findSome?_isSome_iff.mpr ⟨p, mem, ?_⟩⟩
    simp [ht, guard]

/-- Paths are relative to the saved lambda. Both marks are read from its syntax. -/
structure Wire where
  occurrenceMark : Mark
  binderMark : Mark
  occurrence : Addr
  binder : Addr
  deriving Repr, DecidableEq

def localWires (w : Window) (pos neg : Mark) : List Wire :=
  (addresses w.term).filterMap fun v => do
    let some (.var useMark _) := subtree w.term v | none
    guard (useMark == Lineage.inserted neg inputBody)
    let b ← Source.binderAt w.term.erase v
    let some (.lam owner _) := subtree w.term b | none
    guard (owner == Lineage.inserted pos inputBinder)
    return ⟨useMark, owner, v, b⟩

def wires (moves : List Addr) (pos neg : Mark) : Option (List Wire) :=
  (window moves pos).map (localWires · pos neg)

def expected (i : Bool) : Wire :=
  ⟨Lineage.inserted (positive i) inputBody, Lineage.inserted (positive i) inputBinder,
    [.body], []⟩

private def shellShape (i : Bool) : Marked :=
  .lam (Lineage.inserted (positive i) inputBinder) (.var (Lineage.inserted (positive i) inputBody) 0)

private def valid (s : Marked) : Bool := [false, true].all fun i =>
  (shellWindow s (positive i)).all fun w => w.term == shellShape i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem certificate : FiniteSourceHistory.check valid 7 initial = true := by decide +kernel

theorem window_identity (hw : window moves (positive i) = some w) :
    w.term = .lam (Lineage.inserted (positive i) inputBinder)
      (.var (Lineage.inserted (positive i) inputBody) 0) := by
  obtain ⟨_, _, _, _, t, _, _, hpre, hs, _, _, found⟩ := window_event hw
  have extend {a b : Marked} {p : Addr} (path : Reach a b) (last : step b p = some t) : Reach a t := by
    induction path with
    | refl => exact .cons last (.refl _)
    | cons first _ ih => exact .cons first (ih last)
  have ok := FiniteSourceHistory.check_sound certificate (extend (FiniteSourceHistory.reach_of_run hpre) hs)
  have hi : i ∈ [false,true] := by cases i <;> decide
  simpa [found, shellShape] using List.all_eq_true.mp ok i hi

theorem source_wires (seen : Exposes moves) (i j : Bool) :
    wires moves (positive i) (positive j) = some (if i == j then [expected i] else []) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (seen i)
  rw [wires, hw, Option.map_some]
  simp only [localWires, window_identity hw]
  cases i <;> cases j <;> rfl

def binding (moves : List Addr) := BindingChoice.binding fun i j =>
  wires moves (positive i) (positive j)

theorem requires_ann (seen : Exposes moves) (choice : Bool) :
    PreservesBinding (binding moves) choice ↔ choice = true := by
  have diag (i j : Bool) : binding moves i j ↔ i = j := by
    simp only [binding, BindingChoice.binding]
    rw [source_wires seen]
    cases i <;> cases j <;> decide
  cases choice
  · constructor
    · intro h
      exact (diag false true).mp ((h false true).mp (by decide))
    · intro h; contradiction
  · simp [PreservesBinding, Patch.supports_ann, diag]

def defaultMoves : List Addr := RepeatedBinderHistory.defaultMoves

theorem defaultSeen : Exposes defaultMoves := by intro i; cases i <;> decide

/-- The left identity has already been copied again by the last step. -/
theorem past_consumption :
    (run initial defaultMoves).bind (shellWindow · (positive false)) = none := by decide

end S8S10.PortOrigin.RepeatedIdentityHistory
