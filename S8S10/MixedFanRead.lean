import S8S10.MixedUnreadable

namespace S8S10.MixedFanRead

open Readback (view label mate)

/-- This bit is read only after the public view has recognized an auxiliary
    port of a negative fan. Slot one is the left branch and two the right. -/
private def rightBranch (g : Net Tag) (sink : Endpoint) : Bool :=
  match mate g sink with
  | some (.port _ 2) => true
  | _ => false

/-- A diagnostic decoder for a shared application. The two syntax children
    inherit the incoming branch context independently. Only a positive fan
    principal can consume a bit; exhausted fuel or an absent bit fails. -/
def read (g : Net Tag) : Nat → List Nat → List Bool → Endpoint → Option Term
  | 0,_,_,_ => none
  | fuel+1,env,stack,sink =>
    match view g sink with
    | .binder n => (env.finIdxOf? n).map fun i => .var i.val
    | .abstraction n => (read g fuel (n :: env) stack (.port n 2)).map .lam
    | .application f x => do
      let fn ← read g fuel env stack f
      return .app fn (← read g fuel env stack x)
    | .follow e => read g fuel env (rightBranch g sink :: stack) e
    | .stuck =>
      match mate g sink,stack with
      | some (.port n 0),bit :: tail =>
        if label g n == some .dupPos then read g fuel env tail (.port n (if bit then 2 else 1))
        else none
      | _,_ => none

/-- Every successful old observation is preserved at the same fuel, also
    when a surrounding path has already accumulated branch choices. -/
theorem extends_readAt (old : Readback.readAt g fuel env sink = some t) (stack : List Bool) :
    read g fuel env stack sink = some t := by
  induction fuel generalizing env sink t stack with
  | zero => contradiction
  | succ k ih =>
    cases step : view g sink <;> simp only [Readback.readAt,step] at old <;> simp only [read,step]
    case stuck => contradiction
    case binder => exact old
    case abstraction =>
      obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp old
      simp [ih body]
    case application =>
      obtain ⟨f,fn,app⟩ := Option.bind_eq_some_iff.mp old
      obtain ⟨x,arg,rfl⟩ := Option.map_eq_some_iff.mp app
      simp [ih fn,ih arg]
    case follow => exact ih old _

/-- On unannotated graphs this relation only asserts what the finite
    decoder observes. Whether its stack represents a valid copying path is
    a separate question. -/
def Reads (g : Net Tag) (t : Term) : Prop := ∃ k, read g k [] [] (.pin 0) = some t

theorem of_readsRoot (old : ReadsRoot g t) : Reads g t := by
  obtain ⟨k,seen⟩ := old
  exact ⟨k,extends_readAt seen []⟩

open MixedUnreadable (source normalForm finish eagerFinish)

set_option maxRecDepth 100000

/-- The outer and inner lambda bodies enter opposite branches of negative
    fan 30. Both reach the same application, whose argument ends at the
    principal of positive fan 24. Its exits are different ports of LAM 25. -/
theorem branch_wires :
    let g := finish.net
    label g 30 = some .dupNeg ∧ label g 19 = some .app ∧ label g 24 = some .dupPos ∧
    label g 25 = some .lam ∧ label g 8 = some .lam ∧
    mate g (.pin 0) = some (.port 8 0) ∧
    mate g (.port 8 2) = some (.port 30 1) ∧ mate g (.port 25 2) = some (.port 30 2) ∧
    mate g (.port 30 0) = some (.port 19 2) ∧ mate g (.port 19 0) = some (.port 8 1) ∧
    mate g (.port 19 1) = some (.port 24 0) ∧
    mate g (.port 24 1) = some (.port 25 0) ∧ mate g (.port 24 2) = some (.port 25 1) := by
  decide +kernel

/-- Read the same APP argument twice. With the first bit, the physical
    LAM 25 starts a new abstraction. With the other bit, its binder is
    already in scope and supplies de Bruijn variable zero. -/
theorem argument_visits :
    read finish.net 9 [8] [false] (.port 19 1) = some (.lam (.app (.var 1) (.var 0))) ∧
    read finish.net 9 [25,8] [true] (.port 19 1) = some (.var 0) := by decide +kernel

theorem application_visits :
    read finish.net 9 [8] [false] (.port 30 0) = some (.app (.var 0) (.lam (.app (.var 1) (.var 0)))) ∧
    read finish.net 9 [25,8] [true] (.port 30 0) = some (.app (.var 1) (.var 0)) := by decide +kernel

/-- Both previously unreadable terminal graphs give the source's independently
    proved NF with this decoder, from an initially empty branch stack. -/
theorem terminals : Reads finish.net normalForm ∧ Reads eagerFinish.net normalForm ∧
    source.NormalFormOf normalForm := by
  exact ⟨⟨9,by decide +kernel⟩,⟨9,by decide +kernel⟩,MixedUnreadable.source_nf⟩

end S8S10.MixedFanRead
