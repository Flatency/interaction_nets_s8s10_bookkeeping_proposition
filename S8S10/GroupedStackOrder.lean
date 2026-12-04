import S8S10.GroupedChurchCounterexample
import S8S10.FanContext

namespace S8S10.PortOrigin.GroupedStackOrder

open GroupedRequestMachine (Record Node init erase machine)
open GroupedThreeUseRuns (replay replay_trace trace_physical)
open GroupedRequestOrigins (History)
open Readback (mate label view)

def branch (g : Net Tag) (e : Endpoint) :=
  match mate g e with
  | some (.port _ 2) => true
  | _ => false

/-- Check a finite prefix of the candidate read against an expected syntax
    tree. At its depth bound this test accepts every possible continuation. -/
private def agrees (g : Net Tag) : Nat → List Nat → List Bool → Endpoint → Term → Bool
  | 0,_,_,_,_ => true
  | k+1,env,stack,sink,t =>
    match view g sink with
    | .binder n => (env.finIdxOf? n).map (fun i => Term.var i.val) == some t
    | .abstraction n =>
      match t with
      | .lam b => agrees g k (n::env) stack (.port n 2) b
      | _ => false
    | .application f x =>
      match t with
      | .app l r => agrees g k env stack f l && agrees g k env stack x r
      | _ => false
    | .follow e => agrees g k env (branch g sink :: stack) e t
    | .stuck =>
      match mate g sink,stack with
      | some (.port n 0),bit :: tail =>
        label g n == some .dupPos && agrees g k env tail (.port n (if bit then 2 else 1)) t
      | _,_ => false

private theorem read_agrees (seen : MixedFanRead.read g fuel env stack sink = some t) (depth : Nat) :
    agrees g depth env stack sink t := by
  induction fuel generalizing depth env stack sink t with
  | zero => contradiction
  | succ fuel ih =>
    cases depth with
    | zero => rfl
    | succ depth =>
      cases which : view g sink <;> simp only [MixedFanRead.read,which] at seen <;> simp only [agrees,which]
      case binder => exact beq_iff_eq.mpr seen
      case abstraction =>
        obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp seen
        exact ih body _
      case application =>
        obtain ⟨l,fn,rest⟩ := Option.bind_eq_some_iff.mp seen
        obtain ⟨r,arg,last⟩ := Option.bind_eq_some_iff.mp rest
        cases last
        exact Bool.and_eq_true_iff.mpr ⟨ih fn _,ih arg _⟩
      case follow => exact ih seen _
      case stuck =>
        cases hm : mate g sink with
        | none => simp [hm] at seen
        | some ep =>
          cases ep with
          | pin n => simp [hm] at seen
          | port n slot =>
            cases slot with
            | succ slot => simp [hm] at seen
            | zero =>
              cases stack with
              | nil => simp [hm] at seen
              | cons bit tail =>
                by_cases good : label g n = some .dupPos
                · simp [hm,good] at seen ⊢
                  exact ih seen _
                · simp [hm,good] at seen

private def duplicate : Term := .lam (.app (.var 0) (.var 0))
def source : Term := .lam (.app duplicate (.lam (.app duplicate (.app (.var 1) (.var 0)))))
private def hz : Term := .app (.var 1) (.var 0)
private def arm : Term := .app (.var 0) (.lam (.app hz hz))
def normalForm : Term := .lam (.app arm arm)

theorem closed : source.Closed := by simp [source,duplicate,Term.Closed,Term.Scoped]
theorem source_nf : source.NormalFormOf normalForm := Term.normalizeFor_sound (fuel := 8) (by decide)

private def script : List (Nat × Nat) :=
  [(1,0),(13,11),(3,2),(6,5),(18,4),(20,16),(19,22),(26,23),
   (8,7),(17,10),(28,9),(33,21),(35,27),(34,14),(29,32)]
private def result := replay (init (fun _ => true) source) script
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem valid : result.isSome := by decide +kernel
def finish := (result.get valid).2

theorem terminal_run : ∃ cs,
    Schedule.Trace (Fire machine) cs (graphOf (init (fun _ => true) source)) (graphOf finish) ∧
    cs.length = 15 ∧ Schedule.Terminal (PhysStep machine) (graphOf finish) := by
  have hit : replay (init (fun _ => true) source) script = some ((result.get valid).1,finish) :=
    (Option.some_get valid).symm
  obtain ⟨trace,len⟩ := replay_trace hit
  exact ⟨_,trace_physical trace,len,PassiveGraph.terminal_of_passive machine _ (by decide +kernel)⟩

/-- A finite prefix disagrees with the source NF. Increasing the unkeyed
    reader's fuel cannot deliver this NF. -/
theorem unkeyed_fails : ¬ MixedFanRead.Reads (erase finish) normalForm := by
  rintro ⟨fuel,read⟩
  have bad : agrees (erase finish) 20 [] [] (.pin 0) normalForm = false := by decide +kernel
  have ok := read_agrees read 20
  rw [bad] at ok
  contradiction

/-- Diagnose this endpoint with one stack per dynamic request key (owner
    history and cut). Keys come from the local records of visited fans. -/
abbrev Key := History × Source.Addr

def keyAt (g : Net Node) (n : Nat) : Option Key := do
  let .core _ (some data) ← g.nodes.lookup n | none
  let req ← data.request
  return (req.owner,req.cut)

def keyedRead (g : Net Node) : Nat → List Nat → FanContext.Context Key → Endpoint → Option Term
  | 0,_,_,_ => none
  | k+1,env,st,sink =>
    match view (erase g) sink with
    | .binder n => (env.finIdxOf? n).map fun i => .var i.val
    | .abstraction n => (keyedRead g k (n::env) st (.port n 2)).map .lam
    | .application f x => do
      let fn ← keyedRead g k env st f
      return .app fn (← keyedRead g k env st x)
    | .follow (.port n 0) => do
      let key ← keyAt g n
      keyedRead g k env (FanContext.push key (branch (erase g) sink) st) (.port n 0)
    | .follow _ => none
    | .stuck => do
      let some (.port n 0) := mate (erase g) sink | none
      guard (label (erase g) n == some .dupPos)
      let key ← keyAt g n
      let bit :: tail := st key | none
      keyedRead g k env (fun j => if j = key then tail else st j) (.port n (if bit then 2 else 1))

theorem distinct_requests :
    (keyAt finish 24).isSome ∧ keyAt finish 24 = keyAt finish 36 ∧ keyAt finish 24 ≠ keyAt finish 30 := by
  decide +kernel

/-- The right variable of each syntactic D determines its fork cut.
    A lexical lookup on the original term recovers two different binders,
    even though both subterms have the identical syntax λx.x x. -/
private def forkAt (use : Source.Addr) : Option Key :=
  (Source.binderAt source use).map fun owner => (.source owner,use)

theorem source_keys :
    let outer : Source.Addr := [.body,.fn,.body,.arg]
    let inner : Source.Addr := [.body,.arg,.body,.fn,.body,.arg]
    Source.binderAt source outer = some [.body,.fn] ∧
    Source.binderAt source inner = some [.body,.arg,.body,.fn] ∧
    keyAt finish 24 = forkAt outer ∧ keyAt finish 36 = forkAt outer ∧ keyAt finish 30 = forkAt inner := by
  decide +kernel

theorem keyed_recovers : keyedRead finish 20 [] (fun _ => []) (.pin 0) = some normalForm := by decide +kernel

end S8S10.PortOrigin.GroupedStackOrder
