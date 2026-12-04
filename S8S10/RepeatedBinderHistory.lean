import S8S10.RepeatedLocalHistory
import S8S10.SourceHistoryLog
import S8S10.BindingChoice

namespace S8S10.PortOrigin.RepeatedBinderHistory

open Development (Mark Marked)
open Source (Addr)
open RepeatedSource (siteF siteX sharedInnerCut initial)
open RepeatedLocalHistory (subtree)
open RepeatedRecognition (CopyKey sourceKey)
open FiniteSourceHistory (Reach run step log addresses)

def positive (i : Bool) : Mark := ⟨siteF i, []⟩
def negative (j : Bool) : Mark := ⟨siteX j, []⟩
def xBinder : Mark := ⟨sharedInnerCut ++ [.fn], []⟩

/-- Parent marks on the original outer application: its actual and its f binder. -/
def outerKey : CopyKey := ⟨⟨[.arg], []⟩, ⟨[.fn], []⟩⟩

structure Window where
  atPath : Addr
  term : Marked
  deriving Repr, DecidableEq

/-- Search current syntax for the lambda shell copied through this outer use.
    Exposure reads only the lambda constructor and its complete mark. -/
def shellWindow (s : Marked) (pos : Mark) : Option Window :=
  (addresses s).findSome? fun p => do
    let some t@(.lam m _) := subtree s p | none
    guard (m == Lineage.inserted pos xBinder)
    return ⟨p, t⟩

theorem shell_at_path (found : shellWindow s pos = some w) :
    subtree s w.atPath = some w.term ∧ ∃ body, w.term = .lam (Lineage.inserted pos xBinder) body := by
  obtain ⟨p,_,hit⟩ := List.exists_of_findSome?_eq_some found
  cases hs : subtree s p with
  | none => simp [hs] at hit
  | some t =>
    cases t with
    | var m k => simp [hs] at hit
    | app m f a => simp [hs] at hit
    | lam m b =>
      by_cases hm : m = Lineage.inserted pos xBinder
      · have eq : (⟨p, .lam m b⟩ : Window) = w := by simpa [hs, hm, guard] using hit
        exact eq ▸ ⟨hs, ⟨b, by rw [hm]⟩⟩
      · simp [hs, hm, guard, failure] at hit

/-- Retain a shell in the actual result of the outer contraction. A reduction
    inside its argument may already have eliminated the original lambda. -/
def emit (pos : Mark) (s : Marked) (cut : Addr) (t : Marked) : Option Window :=
  if sourceKey s cut = some outerKey then shellWindow t pos else none

def window (moves : List Addr) (pos : Mark) : Option Window :=
  (log (emit pos) initial moves).bind List.head?

def Exposes (moves : List Addr) : Prop :=
  ∀ i, (window moves (positive i)).isSome = true

structure Wire where
  outerUse : Mark
  innerUse : Mark
  occurrence : Addr
  binder : Addr
  deriving Repr, DecidableEq

/-- Inspect the marked variable at each candidate address in the copied lambda.
    Resolve its de Bruijn index, then read the actual owner at the returned path. -/
def localWires (w : Window) (pos neg : Mark) : List Wire :=
  (addresses w.term).filterMap fun v => do
    let some (.var m _) := subtree w.term v | none
    guard (m == Lineage.inserted pos neg)
    let b ← Source.binderAt w.term.erase v
    let some (.lam owner _) := subtree w.term b | none
    guard (owner == Lineage.inserted pos xBinder)
    return ⟨pos, neg, v, b⟩

def wires (moves : List Addr) (pos neg : Mark) : Option (List Wire) :=
  (window moves pos).map fun w => localWires w pos neg

def expected (i j : Bool) : Wire :=
  ⟨positive i, negative j, [.body, if j then .arg else .fn], []⟩

private def memBits (i : Bool) : i ∈ [false, true] := by cases i <;> decide

/-- Only the syntax of a surviving copied shell is certified. In particular,
    the invariant contains no calls to the wire probe or de Bruijn lookup. -/
private def shellShape (i : Bool) : Marked :=
  let m := Lineage.inserted (positive i)
  .lam (m xBinder) (.app (m ⟨xBinder.origin ++ [.body], []⟩)
    (.var (m (negative false)) 0) (.var (m (negative true)) 0))

private def valid (s : Marked) : Bool := [false, true].all fun i =>
  (shellWindow s (positive i)).all fun w => w.term == shellShape i

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid_initial : FiniteSourceHistory.check valid 7 initial = true := by
  decide +kernel

private theorem shell_shape (reached : Reach initial t)
    (hw : shellWindow t (positive i) = some w) : w.term = shellShape i := by
  have ok := List.all_eq_true.mp (FiniteSourceHistory.check_sound valid_initial reached) i (memBits i)
  simpa [hw] using ok

/-- A successful read factors the supplied legal script around the real outer
    beta step. Its result contains the saved shell at the recorded address. -/
theorem window_event (found : window moves pos = some w) :
    ∃ pre cut post s t final, moves = pre ++ cut :: post ∧
      run initial pre = some s ∧ step s cut = some t ∧ run initial moves = some final ∧
      sourceKey s cut = some outerKey ∧ shellWindow t pos = some w := by
  unfold window at found
  cases h : log (emit pos) initial moves with
  | none => simp [h] at found
  | some saved =>
    cases saved with
    | nil => simp [h] at found
    | cons a tail =>
      have eq : a = w := by simpa [h] using found
      subst a
      have legal := FiniteSourceHistory.log_legal (emit := emit pos) moves initial
      rw [h] at legal
      obtain ⟨final, total⟩ := Option.isSome_iff_exists.mp legal.symm
      obtain ⟨pre,cut,post,s,t,hs,hr,hstep,hm⟩ :=
        (FiniteSourceHistory.mem_log_iff h).mp (List.mem_cons_self (a := w) (l := tail))
      unfold emit at hm
      split at hm
      · exact ⟨pre,cut,post,s,t,final,hs,hr,hstep,total,by assumption,hm⟩
      · contradiction

private theorem reach_after (hr : run s ps = some u) (hs : step u p = some t) : Reach s t := by
  have reach := FiniteSourceHistory.reach_of_run hr
  clear hr
  induction reach with
  | refl => exact .cons hs (.refl _)
  | cons h _ ih => exact .cons h (ih hs)

/-- In this source, a missing first-generation x shell can appear only at the
    contraction with these outer parent marks. This invariant inspects shells
    and redex keys alone. -/
private def creationOK (s : Marked) : Bool :=
  (FiniteSourceHistory.redexAddresses s).all fun cut =>
    sourceKey s cut == some outerKey || (step s cut).all fun t => [false, true].all fun i =>
      (shellWindow s (positive i)).isSome || (shellWindow t (positive i)).isNone

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem creation_initial : FiniteSourceHistory.check creationOK 7 initial = true := by
  decide +kernel

private theorem creates_at_outer (hs : Reach initial s) (fired : step s p = some t)
    (absent : shellWindow s (positive i) = none) (present : shellWindow t (positive i) = some w) :
    sourceKey s p = some outerKey := by
  have ok := List.all_eq_true.mp (FiniteSourceHistory.check_sound creation_initial hs) p
    (FiniteSourceHistory.mem_redexAddresses.mpr ⟨t, fired⟩)
  simp only [Bool.or_eq_true, beq_iff_eq, fired, Option.all_some] at ok
  rcases ok with key | others
  · exact key
  · have hi := List.all_eq_true.mp others i (memBits i)
    simp [absent, present] at hi

private theorem birth_in_prefix (reached : Reach initial s)
    (start : shellWindow s (positive i) = none) (finished : run s prefixMoves = some t)
    (visible : (shellWindow t (positive i)).isSome = true) :
    ∃ pre cut post a b w, prefixMoves = pre ++ cut :: post ∧
      run s pre = some a ∧ step a cut = some b ∧ emit (positive i) a cut b = some w := by
  induction prefixMoves generalizing s with
  | nil =>
    cases finished
    simp [start] at visible
  | cons p ps ih =>
    cases hs : step s p with
    | none => simp [run, hs] at finished
    | some u =>
      cases hw : shellWindow u (positive i) with
      | some w =>
        exact ⟨[],p,ps,s,u,w,rfl,rfl,hs,by simp [emit, creates_at_outer reached hs start hw, hw]⟩
      | none =>
        obtain ⟨rs, hr⟩ := reached.exists_run
        obtain ⟨pre,cut,post,a,b,w,hm,hpre,hstep,hem⟩ :=
          ih (reach_after hr hs) hw (by simpa [run, hs] using finished)
        exact ⟨p :: pre,cut,post,a,b,w,by simp [hm],by simpa [run, hs] using hpre,hstep,hem⟩

/-- Equivalent description using only ordinary successful replay and visibility
    of each copied lambda somewhere in a prefix. The prefixes may be different,
    and the final state is free to have consumed either shell. -/
theorem exposes_iff_prefixes : Exposes moves ↔
    (∃ final, run initial moves = some final) ∧ ∀ i, ∃ pre post t,
      moves = pre ++ post ∧ run initial pre = some t ∧ (shellWindow t (positive i)).isSome = true := by
  constructor
  · intro seen
    have event (i : Bool) := window_event (Option.some_get (seen i)).symm
    obtain ⟨_,_,_,_,_,final,_,_,_,total,_⟩ := event false
    refine ⟨⟨final,total⟩, ?_⟩
    intro i
    obtain ⟨pre,cut,post,s,t,_,eq,hr,hstep,_,_,shell⟩ := event i
    refine ⟨pre ++ [cut],post,t,by simpa using eq,?_,Option.isSome_iff_exists.mpr ⟨_,shell⟩⟩
    have lastStep {a b : Marked} {ps : List Addr} (h : run a ps = some b) :
        run a (ps ++ [cut]) = step b cut := by
      induction ps generalizing a with
      | nil => cases h; simp [run]
      | cons p rest ih =>
        cases hnext : step a p with
        | none => simp [run, hnext] at h
        | some u => simpa [run, hnext] using ih (by simpa [run, hnext] using h)
    exact (lastStep hr).trans hstep
  · rintro ⟨⟨final,total⟩,prefixes⟩ i
    obtain ⟨pre,post,t,eq,hr,visible⟩ := prefixes i
    have absent : shellWindow initial (positive i) = none := by cases i <;> decide
    obtain ⟨front,cut,back,a,b,w,ev,hfront,hs,hem⟩ :=
      birth_in_prefix (.refl _) absent hr visible
    have legal := FiniteSourceHistory.log_legal (emit := emit (positive i)) moves initial
    rw [total] at legal
    obtain ⟨saved,logged⟩ := Option.isSome_iff_exists.mp legal
    have member : w ∈ saved := (FiniteSourceHistory.mem_log_iff logged).mpr
      ⟨front,cut,back ++ post,a,b,by simp [eq,ev],hfront,hs,hem⟩
    cases saved with
    | nil => contradiction
    | cons hd tl => simp [window, logged]

private theorem saved_shape (hw : window moves (positive i) = some w) : w.term = shellShape i := by
  obtain ⟨_,_,_,_,_,_,_,hr,hstep,_,_,shell⟩ := window_event hw
  exact shell_shape (reach_after hr hstep) shell

/-- Marks of the saved lambda and each input x use, read at the two local
    paths independently of any graph handles or choices. -/
theorem window_marks (hw : window moves (positive i) = some w) (j : Bool) :
    RepeatedSource.markAt w.term [] = some (RepeatedRecognition.callKey i).binder ∧
    RepeatedSource.markAt w.term (expected i j).occurrence = some ⟨siteX j, [siteF i]⟩ := by
  rw [saved_shape hw]
  cases i <;> cases j <;> decide

theorem source_wires (seen : Exposes moves) (i j : Bool) :
    wires moves (positive i) (negative j) = some [expected i j] := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (seen i)
  have shape := saved_shape hw
  cases w with
  | mk p t =>
    change t = shellShape i at shape
    subst t
    rw [wires, hw]
    cases i <;> cases j <;> rfl

def binding (moves : List Addr) := BindingChoice.binding fun i j =>
  wires moves (positive i) (negative j)

theorem requires_comm (seen : Exposes moves) (choice : Bool) :
    PreservesBinding (binding moves) choice ↔ choice = false := by
  have full (i j : Bool) : binding moves i j := by
    simp [binding, BindingChoice.binding, source_wires seen]
  cases choice with
  | false => simp [PreservesBinding, Patch.supports_comm, full]
  | true =>
    constructor
    · intro h
      have impossible := (h false true).mpr (full false true)
      contradiction
    · intro h; contradiction

/-- This legal suffix consumes the left copied x shell after its birth. -/
def defaultMoves : List Addr := [[], RepeatedSource.innerAfter false, RepeatedSource.innerAfter false]

theorem defaultSeen : Exposes defaultMoves := by intro i; cases i <;> decide

theorem default_consumes : (run initial defaultMoves).bind (shellWindow · (positive false)) = none ∧
    run initial defaultMoves = some
      ((step RepeatedSource.afterCall₀ (RepeatedSource.innerAfter false)).get (by decide)) := by decide

/-- Reducing the shared inner application before the outer beta destroys the
    x binder. The subsequent outer contraction therefore yields no windows. -/
theorem consumed_before_outer :
    (run initial [sharedInnerCut, []]).isSome = true ∧
    ∀ i, window [sharedInnerCut, []] (positive i) = none := by
  exact ⟨by decide, by intro i; cases i <;> decide⟩

end S8S10.PortOrigin.RepeatedBinderHistory
