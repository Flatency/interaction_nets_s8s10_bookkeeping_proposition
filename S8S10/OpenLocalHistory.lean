import S8S10.FiniteSourceHistory
import S8S10.PortOrigin
import S8S10.RepeatedLocalHistory

namespace S8S10.PortOrigin.OpenLocalHistory

open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (Reach step)

def initial : Marked := Development.run Source.openSource []

def positive (i : Bool) : AuxOrigin :=
  ⟨Source.originalY, .binder, .useSite (Source.outerSite i)⟩

def negative (j : Bool) : AuxOrigin :=
  ⟨Source.originalZ, .body, .useSite (Source.innerSite j)⟩

/-- Keep the lambda actually encountered and its absolute address at this step. -/
structure Window where
  atPath : Addr
  mark : Mark
  body : Marked
  deriving Repr, DecidableEq

def Window.term (w : Window) : Marked := .lam w.mark w.body

private def hasInnerShell (i j : Bool) : Marked → Bool
  | .var .. => false
  | .lam m b =>
    (m.origin == Source.originalZ && m.copies.contains (Source.outerSite i) &&
      m.copies.contains (Source.innerSite j)) || hasInnerShell i j b
  | .app _ f a => hasInnerShell i j f || hasInnerShell i j a

private def findWindow (i : Bool) (atPath : Addr) : Marked → Option Window
  | .var .. => none
  | .lam m b =>
    if m.origin == Source.originalY && m.copies.contains (Source.outerSite i) &&
        hasInnerShell i false b && hasInnerShell i true b then some ⟨atPath, m, b⟩
    else findWindow i (atPath ++ [.body]) b
  | .app _ f a =>
    (findWindow i (atPath ++ [.fn]) f).orElse fun _ => findWindow i (atPath ++ [.arg]) a

/-- Exposure uses only the birthmarks on lambda shells. No variable leaf,
    owner lookup, or choice of fan patch participates in this test. -/
def shellWindow (t : Marked) (i : Bool) : Option Window := findWindow i [] t

private theorem findWindow_subtree (t : Marked) (p : Addr) (hit : findWindow i p t = some w) :
    ∃ q, w.atPath = p ++ q ∧ RepeatedLocalHistory.subtree t q = some w.term := by
  induction t generalizing p with
  | var => contradiction
  | lam m b ih =>
    unfold findWindow at hit
    split at hit
    · cases hit
      exact ⟨[],by simp,rfl⟩
    · obtain ⟨q,where_,atTerm⟩ := ih _ hit
      exact ⟨.body :: q,by simpa using where_,atTerm⟩
  | app m f a ihf iha =>
    cases left : findWindow i (p ++ [.fn]) f with
    | none =>
      obtain ⟨q,where_,atTerm⟩ := iha (p ++ [.arg]) (by simpa [findWindow,left] using hit)
      exact ⟨.arg :: q,by simpa using where_,atTerm⟩
    | some z =>
      obtain rfl : z = w := by simpa [findWindow,left] using hit
      obtain ⟨q,where_,atTerm⟩ := ihf _ left
      exact ⟨.fn :: q,by simpa using where_,atTerm⟩

/-- A saved lambda is precisely the marked subterm at its recorded address. -/
theorem shellWindow_subtree (hit : shellWindow t i = some w) :
    RepeatedLocalHistory.subtree t w.atPath = some w.term := by
  obtain ⟨q,where_,atTerm⟩ := findWindow_subtree t [] hit
  simpa [where_] using atTerm

/-- An outer contraction can expose already duplicated inner shells. An inner
    contraction after the outer contraction belongs to the use in its own mark. -/
def birth (s : Marked) (p : Addr) (i : Bool) : Bool :=
  (RepeatedSource.markAt s p).any fun redex =>
    redex.origin == [] ||
      (redex.origin == Source.innerRedex && redex.copies.contains (Source.outerSite i))

/-- Replay the supplied current addresses. A failed beta step invalidates the
    entire script. Save the earliest exposed window for this particular outer
    use, even if a later step consumes the copied lambda. -/
def watch (s : Marked) (i : Bool) : List Addr → Option (Option Window)
  | [] => some none
  | p :: ps => do
    let t ← step s p
    let later ← watch t i ps
    if birth s p i then
      return (shellWindow t i).orElse (fun _ => later)
    return later

def window (script : List Addr) (i : Bool) := (watch initial i script).join

def Exposes (script : List Addr) : Prop := ∀ i, (window script i).isSome = true

/-- Both endpoints are relative to the copied lambda in the selected frame.
    The outer use names this copy across schedules that place it at different
    absolute paths. -/
structure Wire where
  outerUse : Addr
  occurrence : Addr
  binder : Addr
  deriving Repr, DecidableEq

/-- Walk syntax to just those variable leaves carrying the negative port's
    provenance. The other descendants contribute no records. -/
private def variableLeaves (neg : AuxOrigin) (here : Addr) : Marked → List Addr
  | .var m _ =>
    if ComesFrom neg none ⟨m.origin, here, m.copies⟩ then [here] else []
  | .lam _ b => variableLeaves neg (here ++ [.body]) b
  | .app _ f a => variableLeaves neg (here ++ [.fn]) f ++ variableLeaves neg (here ++ [.arg]) a

/-- Inspect only the saved lambda. Resolve the actual de Bruijn index of each
    matching variable, then test the mark on that binder against the positive port. -/
def localWires (w : Window) (pos neg : AuxOrigin) : List Wire :=
  let t := w.term
  (variableLeaves neg [] t).filterMap fun v => do
    let b ← Source.binderAt t.erase v
    let m ← RepeatedSource.markAt t b
    guard (decide (ComesFrom pos none ⟨m.origin, b, m.copies⟩))
    let .useSite use := pos.leaf | none
    return ⟨use, v, b⟩

private def outerBranch (pos : AuxOrigin) : Option Bool := do
  let .useSite p := pos.leaf | none
  [false, true].find? fun i => Source.outerSite i == p

def wires (script : List Addr) (pos neg : AuxOrigin) : Option (List Wire) := do
  let i ← outerBranch pos
  let w ← window script i
  return localWires w pos neg

def expected (i j : Bool) : Wire :=
  ⟨Source.outerSite i, [.body, if j then .arg else .fn, .body], []⟩

private def valid (s : Marked) : Bool :=
  [false, true].all fun i => (shellWindow s i).all fun w =>
    [false, true].all fun j => localWires w (positive i) (negative j) == [expected i j]

private theorem memBits (i : Bool) : i ∈ [false, true] := by cases i <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_valid : FiniteSourceHistory.check valid 12 initial = true := by
  decide +kernel

theorem frame_wires {s : Marked} (reachable : Reach initial s) {i w}
    (found : shellWindow s i = some w) (j : Bool) :
    localWires w (positive i) (negative j) = [expected i j] := by
  have ok := FiniteSourceHistory.check_sound all_valid reachable
  have part := List.all_eq_true.mp ok i (memBits i)
  simp only [found, Option.all_some] at part
  exact beq_iff_eq.mp (List.all_eq_true.mp part j (memBits j))

private theorem appendStep {s t : Marked} (reach : Reach initial s) (hstep : step s p = some t) :
    Reach initial t := by
  have extend {a b c : Marked} (ab : Reach a b) (bc : Reach b c) : Reach a c := by
    induction ab with
    | refl => exact bc
    | cons hs _ ih => exact .cons hs (ih bc)
  exact extend reach (.cons hstep (.refl _))

private theorem saved_sound {s : Marked} (reachable : Reach initial s) {i w} {ps : List Addr}
    (found : watch s i ps = some (some w)) (j : Bool) :
    localWires w (positive i) (negative j) = [expected i j] := by
  induction ps generalizing s with
  | nil => simp [watch] at found
  | cons p ps ih =>
    cases hs : step s p with
    | none => simp [watch, hs] at found
    | some t =>
      have reached := appendStep reachable hs
      cases hl : watch t i ps with
      | none => simp [watch, hs, hl] at found
      | some later =>
        by_cases hb : birth s p i = true
        · cases hw : shellWindow t i with
          | none =>
            have eq : later = some w := by simpa [watch, hs, hl, hb, hw] using found
            exact ih reached (eq ▸ hl)
          | some v =>
            have eq : v = w := by simpa [watch, hs, hl, hb, hw] using found
            exact frame_wires reached (eq ▸ hw) j
        · have eq : later = some w := by simpa [watch, hs, hl, hb] using found
          exact ih reached (eq ▸ hl)

theorem wires_eq {script : List Addr} (exposed : Exposes script) (i j : Bool) :
    wires script (positive i) (negative j) = some [expected i j] := by
  have branch : outerBranch (positive i) = some i := by cases i <;> decide
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (exposed i)
  have recorded : watch initial i script = some (some w) := by
    cases hv : watch initial i script with
    | none => simp [window, hv] at hw
    | some v =>
      have eq : v = some w := by simpa [window, hv] using hw
      rw [eq]
  simp [wires, branch, hw, saved_sound (.refl initial) recorded j]

theorem same_wires {a b : List Addr} (ha : Exposes a) (hb : Exposes b) (i j : Bool) :
    wires a (positive i) (negative j) = wires b (positive i) (negative j) :=
  (wires_eq ha i j).trans (wires_eq hb i j).symm

def binding (script : List Addr) (i j : Bool) : Prop :=
  (wires script (positive i) (negative j)).any (fun ws => !ws.isEmpty) = true

theorem requires_comm {script : List Addr} (seen : Exposes script) (choice : Bool) :
    PreservesBinding (binding script) choice ↔ choice = false := by
  have full (i j : Bool) : binding script i j := by simp [binding, wires_eq seen]
  cases choice with
  | false => simp [PreservesBinding, Patch.supports_comm, full]
  | true =>
    constructor
    · intro supported
      have bad := (supported false true).mpr (full false true)
      contradiction
    · intro h
      contradiction

def innerFirst : List Addr := [Source.innerRedex, []]

def outerFirst : List Addr :=
  [[], Source.copyY false ++ [.body], Source.copyY true ++ [.body]]

/-- Contract the (Z Z) beneath the left copied Y before firing the right
    inner redex. The two Z copies disappear together at the intervening step. -/
def staggered : List Addr :=
  [[], Source.copyY false ++ [.body], Source.copyY false ++ [.body],
    Source.copyY true ++ [.body]]

theorem orders_expose : Exposes innerFirst ∧ Exposes outerFirst ∧ Exposes staggered := by
  constructor
  · intro i; cases i <;> decide
  constructor <;> intro i <;> cases i <;> decide


/-- Every reported wire carries the actual lexical equality in its retained
    source frame, even when the caller supplies arbitrary port origins. -/
theorem lexical {w pos neg v} (found : v ∈ localWires w pos neg) :
    Source.binderAt w.term.erase v.occurrence = some v.binder := by
  obtain ⟨a, _, hit⟩ := List.mem_filterMap.mp found
  cases hb : Source.binderAt w.term.erase a with
  | none => simp [hb] at hit
  | some b =>
    cases hm : RepeatedSource.markAt w.term b with
    | none => simp [hb, hm] at hit
    | some m =>
      by_cases hp : ComesFrom pos none ⟨m.origin, b, m.copies⟩
      · cases hu : pos.leaf with
        | output pin => simp [hb, hu, guard] at hit
        | useSite use =>
          have eq : (⟨use, a, b⟩ : Wire) = v := by simpa [hb, hm, hp, hu, guard] using hit
          exact eq ▸ hb
      · simp [hb, hm, hp, guard] at hit
        contradiction

private theorem legal_watch {s : Marked} {i ps report} (h : watch s i ps = some report) :
    ∃ t, FiniteSourceHistory.run s ps = some t := by
  induction ps generalizing s report with
  | nil => exact ⟨_, rfl⟩
  | cons p ps ih =>
    cases hs : step s p with
    | none => simp [watch, hs] at h
    | some t =>
      cases hl : watch t i ps with
      | none => simp [watch, hs, hl] at h
      | some later =>
        obtain ⟨u, hu⟩ := ih hl
        exact ⟨u, by simp [FiniteSourceHistory.run, hs, hu]⟩

theorem Exposes.legal {script : List Addr} (seen : Exposes script) :
    ∃ t, FiniteSourceHistory.run initial script = some t ∧ Source.openSource.Reduces t.erase := by
  have h := seen false
  cases hw : watch initial false script with
  | none => simp [window, hw] at h
  | some w =>
    obtain ⟨t, ht⟩ := legal_watch hw
    exact ⟨t, ht, (FiniteSourceHistory.reach_of_run ht).erase⟩

/-- The inner-first and outer-first executions really have different retained
    substitution trails at each occurrence despite agreeing on their lexical wire. -/
def rawTrail (script : List Addr) (i j : Bool) : Option (List Addr) := do
  let w ← window script i
  let m ← RepeatedSource.markAt w.term (expected i j).occurrence
  return m.copies

theorem different_trails (i j : Bool) :
    rawTrail innerFirst i j = some [Source.outerSite i, Source.innerSite j] ∧
    rawTrail outerFirst i j = some [Source.outerSite i, Source.innerSite j, Source.outerSite i] := by
  cases i <;> cases j <;> decide

/-- None of the five actual states of this execution contains both windows. -/
theorem staggered_never_simultaneous (k : Fin (staggered.length + 1)) :
    (FiniteSourceHistory.run initial (staggered.take k.val)).map
      (fun t => (shellWindow t false).isSome && (shellWindow t true).isSome) = some false := by
  have all : ∀ n : Fin (staggered.length + 1),
      (FiniteSourceHistory.run initial (staggered.take n.val)).map
        (fun t => (shellWindow t false).isSome && (shellWindow t true).isSome) = some false := by
    decide
  exact all k

/-- Reducing (Z Z) inside the shared Y before duplicating Y consumes the
    two inner shells. Both named redexes fire, but neither copied Y ever
    exposes the local meeting. -/
def consumedBeforeOuter : List Addr := [Source.innerRedex, Source.innerRedex, []]

theorem consumed_before_outer :
    (FiniteSourceHistory.run initial consumedBeforeOuter).isSome = true ∧
    ∀ i, window consumedBeforeOuter i = none := by
  constructor
  · decide
  · intro i; cases i <;> decide
end S8S10.PortOrigin.OpenLocalHistory
