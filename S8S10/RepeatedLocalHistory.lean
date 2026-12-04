import S8S10.FiniteSourceHistory
import S8S10.RepeatedRecognition
import S8S10.PortOrigin

namespace S8S10.PortOrigin.RepeatedLocalHistory

open Development (Mark Marked)
open Source (Addr)
open FiniteSourceHistory (Reach step)
open RepeatedRecognition (callKey sourceKey)
open RepeatedSource (sharedInnerCut inputI siteX siteF)
open RepeatedMeetings (expected)

/-- Read a subtree using addresses in the current marked term. -/
def subtree : Marked → Addr → Option Marked
  | t, [] => some t
  | .lam _ b, .body :: p => subtree b p
  | .app _ f _, .fn :: p => subtree f p
  | .app _ _ a, .arg :: p => subtree a p
  | _, _ => none

/-- The local output of this particular source event. -/
def contractumAt (t : Marked) (cut : Addr) : Option Marked := do
  let .app _ (.lam _ b) a ← subtree t cut | none
  return Development.inst b a

/-- The local substitution result is found at exactly the old cut in the
actual next global state, including cuts underneath enclosing lambdas. -/
theorem subtree_after_step {s u : Marked} {p : Addr} (h : step s p = some u) :
    subtree u p = contractumAt s p := by
  induction s generalizing p u with
  | var m k =>
    cases p with
    | nil => simp [step, RepeatedSource.stepAt] at h
    | cons d p => cases d <;> simp [step, RepeatedSource.stepAt] at h
  | lam m b ih =>
    cases p with
    | nil => simp [step, RepeatedSource.stepAt] at h
    | cons d p =>
      cases d <;> first | simp [step, RepeatedSource.stepAt] at h; done | skip
      rw [FiniteSourceHistory.step_body, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      exact ih hv
  | app m f a ihf iha =>
    cases p with
    | nil =>
      cases f <;> simp [step, RepeatedSource.stepAt] at h
      subst u
      simp [subtree, contractumAt]
    | cons d p =>
      cases d with
      | body => cases f <;> simp [step, RepeatedSource.stepAt] at h
      | fn =>
        rw [FiniteSourceHistory.step_fn, Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        exact ihf hv
      | arg =>
        rw [FiniteSourceHistory.step_arg, Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        exact iha hv

def shape (i : Bool) : Marked :=
  let m := fun p => (⟨p, [siteF i]⟩ : Mark)
  .app (m sharedInnerCut)
    (.lam (m (sharedInnerCut ++ [.fn]))
      (.app (m (sharedInnerCut ++ [.fn, .body])) (.var (m (siteX false)) 0)
        (.var (m (siteX true)) 0)))
    (.lam (m inputI) (.var (m (inputI ++ [.body])) 0))

private def rootOK (t : Marked) :=
  [false, true].all fun i =>
    !(sourceKey t [] == some (callKey i)) || t == shape i

private def allOK : Marked → Bool
  | t@(.var ..) => rootOK t
  | t@(.lam _ b) => rootOK t && allOK b
  | t@(.app _ f a) => rootOK t && (allOK f && allOK a)

private theorem subtree_key {t : Marked} {cut : Addr} (ok : allOK t = true)
    (key : sourceKey t cut = some (callKey i)) : subtree t cut = some (shape i) := by
  have atRoot (u : Marked) (ok : rootOK u = true) (key : sourceKey u [] = some (callKey i)) :
      u = shape i := by
    have hi : i ∈ [false, true] := by cases i <;> decide
    simpa [rootOK, key] using (List.all_eq_true.mp ok i hi)
  induction t generalizing cut with
  | var m k =>
    cases cut with
    | nil => exact congrArg some (atRoot _ ok key)
    | cons d p => cases d <;> simp [sourceKey, RepeatedSource.markAt] at key
  | lam m b ih =>
    simp only [allOK, Bool.and_eq_true] at ok
    obtain ⟨root, body⟩ := ok
    cases cut with
    | nil => exact congrArg some (atRoot _ root key)
    | cons d p =>
      cases d <;> first | exact ih body key | simp [sourceKey, RepeatedSource.markAt] at key
  | app m f a ihf iha =>
    simp only [allOK, Bool.and_eq_true] at ok
    obtain ⟨root, fnOK, argOK⟩ := ok
    cases cut with
    | nil => exact congrArg some (atRoot _ root key)
    | cons d p =>
      cases d <;> first | exact ihf fnOK key | exact iha argOK key |
        simp [sourceKey, RepeatedSource.markAt] at key

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem certificate : FiniteSourceHistory.check allOK 7 RepeatedSource.initial = true := by
  decide +kernel

/-- In every legal finite prefix, the two parent marks identify the whole redex
at its present address, including the two still-bound uses and the closed actual. -/
theorem event_shape (history : Reach RepeatedSource.initial t)
    (key : sourceKey t cut = some (callKey i)) : subtree t cut = some (shape i) :=
  subtree_key (FiniteSourceHistory.check_sound certificate history) key

private theorem step_of_subtree {s : Marked} {p : Addr}
    (h : subtree s p = some (.app m (.lam n b) a)) : ∃ u, step s p = some u := by
  induction s generalizing p with
  | var v k =>
    cases p with
    | nil => simp [subtree] at h
    | cons d p => cases d <;> simp [subtree] at h
  | lam v body ih =>
    cases p with
    | nil => simp [subtree] at h
    | cons d p =>
      cases d <;> first | simp [subtree] at h; done | skip
      obtain ⟨u, hu⟩ := ih h
      exact ⟨_, by rw [FiniteSourceHistory.step_body, hu]; rfl⟩
  | app v f arg ihf iha =>
    cases p with
    | nil =>
      change some (Marked.app v f arg) = _ at h
      cases h
      exact ⟨_, rfl⟩
    | cons d p =>
      cases d with
      | body => simp [subtree] at h
      | fn =>
        obtain ⟨u, hu⟩ := ihf h
        exact ⟨_, by rw [FiniteSourceHistory.step_fn, hu]; rfl⟩
      | arg =>
        obtain ⟨u, hu⟩ := iha h
        exact ⟨_, by rw [FiniteSourceHistory.step_arg, hu]; rfl⟩

/-- Matching the two parents always permits an actual next beta step. -/
theorem event_fires (history : Reach RepeatedSource.initial t)
    (key : sourceKey t cut = some (callKey i)) : ∃ u, step t cut = some u :=
  step_of_subtree (event_shape history key)

def binder (j : Bool) : Addr := [if j then .arg else .fn]
def occurrence (j : Bool) : Addr := binder j ++ [.body]

/-- Look for the port's target in the local substitution result. A variable
belongs to the body socket of I only when its original address and the whole
insertion history match. The returned paths are relative to the event. -/
def fibre (port : Lineage.Port) (here : Addr) : Marked → List Addr
  | .var m _ =>
    if port.side == .body && m == { Lineage.inserted port.request port.target with
      origin := port.target.origin ++ [.body] } then [here] else []
  | .lam m b =>
    (if port.side == .binder && m == Lineage.inserted port.request port.target then [here] else [])
      ++ fibre port (here ++ [.body]) b
  | .app _ f a => fibre port (here ++ [.fn]) f ++ fibre port (here ++ [.arg]) a

def wires (u : Marked) (p n : Option Lineage.Port) : Option (List (Addr × Addr)) := do
  let pos ← p
  let neg ← n
  guard (pos.side == .binder && neg.side == .body)
  let candidates := fibre pos [] u
  return (fibre neg [] u).filterMap fun v => do
    let owner ← Source.binderAt u.erase v
    guard (candidates.contains owner)
    return (v, owner)

/-- The two calls use the same original I and x sites. The complete
insertion mark selects just this call's local lambda or variable. -/
theorem port_fibres (history : Reach RepeatedSource.initial t)
    (key : sourceKey t cut = some (callKey i)) (k j : Bool) :
    (contractumAt t cut).map (fibre (expected .binder k j) []) =
      some (if i == k then [binder j] else []) ∧
    (contractumAt t cut).map (fibre (expected .body k j) []) =
      some (if i == k then [occurrence j] else []) := by
  unfold contractumAt
  rw [event_shape history key]
  cases i <;> cases k <;> cases j <;> decide

theorem local_probe (history : Reach RepeatedSource.initial t)
    (key : sourceKey t cut = some (callKey i)) (k k' j l : Bool) :
    (contractumAt t cut).bind (fun u => wires u (some (expected .binder k j))
      (some (expected .body k' l))) =
      some (if i == k && i == k' && j == l then [(occurrence l, binder j)] else []) := by
  unfold contractumAt
  rw [event_shape history key]
  cases i <;> cases k <;> cases k' <;> cases j <;> cases l <;> decide

/-- All four entries are computed in the actual contractum of this history's
event. Each nonempty entry names both ends of its de Bruijn binding. -/
theorem local_wires (history : Reach RepeatedSource.initial t)
    (key : sourceKey t cut = some (callKey i)) (j l : Bool) :
    (contractumAt t cut).bind (fun u => wires u (some (expected .binder i j))
      (some (expected .body i l))) =
      some (if j == l then [(occurrence l, binder j)] else []) := by
  simpa using local_probe history key i i j l

def bindingAt (t : Marked) (cut : Addr) (i j l : Bool) : Prop :=
  ((contractumAt t cut).bind fun u =>
    wires u (some (expected .binder i j)) (some (expected .body i l))).any
      (fun ws => !ws.isEmpty) = true

theorem local_requires_ann (history : Reach RepeatedSource.initial t)
    (key : sourceKey t cut = some (callKey i)) (choice : Bool) :
    PreservesBinding (bindingAt t cut i) choice ↔ choice = true := by
  have diag (j l : Bool) : bindingAt t cut i j l ↔ j = l := by
    unfold bindingAt
    rw [local_wires history key]
    cases j <;> cases l <;> decide
  cases choice
  · constructor
    · intro h
      exact (diag false true).mp ((h false true).mp (by decide))
    · intro h; contradiction
  · simp [PreservesBinding, Patch.supports_ann, diag]

/-- Before invoking the selected callee its redex lives under a lambda.
Invoking it first exposes the same two parents at the shortened address. -/
def underLambda (i : Bool) : Addr := RepeatedSource.innerAfter i ++ [.fn, .body]

theorem two_event_addresses (i : Bool) :
    ∃ before after,
      Reach RepeatedSource.initial before ∧
      step before (RepeatedSource.innerAfter i) = some after ∧
      sourceKey before (underLambda i) = some (callKey i) ∧
      sourceKey after (RepeatedSource.innerAfter i) = some (callKey i) ∧
      underLambda i ≠ RepeatedSource.innerAfter i := by
  refine ⟨RepeatedSource.afterOuter, if i then RepeatedSource.rightCallFirst
    else RepeatedSource.afterCall₀, .cons (p := []) (by rfl) (.refl _), ?_⟩
  cases i <;> decide

/-- One may consume the two copies immediately inside the uninvoked callee.
At the next state the old contractum is gone; the two selected steps record
both the moment at which it existed and the moment at which it was consumed. -/
theorem transient_frontier (i : Bool) :
    ∃ before born later,
      Reach RepeatedSource.initial before ∧
      sourceKey before (underLambda i) = some (callKey i) ∧
      step before (underLambda i) = some born ∧ step born (underLambda i) = some later ∧
      subtree born (underLambda i) = contractumAt before (underLambda i) ∧
      subtree later (underLambda i) ≠ contractumAt before (underLambda i) := by
  let pre := RepeatedSource.afterOuter
  let p := underLambda i
  let born := (step pre p).getD pre
  let later := (step born p).getD pre
  have legal : step pre p = some born := by cases i <;> decide
  refine ⟨pre, born, later, .cons (p := []) (by rfl) (.refl _), ?_, legal, ?_,
    subtree_after_step legal, ?_⟩ <;> cases i <;> decide

end S8S10.PortOrigin.RepeatedLocalHistory
