import S8S10.GroupedKeyedObservation

namespace S8S10.PortOrigin.KeyedReadObstruction

open GroupedRequestMachine (Node erase)
open GroupedStackOrder (Key keyAt keyedRead branch)
open Readback (view mate label)

/-- Search to bounded depth for a local obstruction to a complete read.
    A zero budget leaves the search inconclusive. Either missing operand
    obstructs an application, independently of which operand is read first. -/
def blockedAt (g : Net Node) :
    Nat → List Nat → FanContext.Context Key → Endpoint → Bool
  | 0, _, _, _ => false
  | k+1, env, st, sink =>
    match view (erase g) sink with
    | .binder n => (env.finIdxOf? n).isNone
    | .abstraction n => blockedAt g k (n :: env) st (.port n 2)
    | .application f x => blockedAt g k env st f || blockedAt g k env st x
    | .follow (.port n 0) =>
      match keyAt g n with
      | none => true
      | some key => blockedAt g k env (FanContext.push key (branch (erase g) sink) st) (.port n 0)
    | .follow _ => true
    | .stuck =>
      match mate (erase g) sink with
      | some (.port n 0) =>
        if label (erase g) n == some .dupPos then
          match keyAt g n with
          | none => true
          | some key =>
            match st key with
            | [] => true
            | bit :: tail => blockedAt g k env (fun j => if j = key then tail else st j)
                (.port n (if bit then 2 else 1))
        else true
      | _ => true

/-- The positive fan and its record are present, but its request has no
    pending branch at this position. One unit of fuel certifies this leaf. -/
theorem empty_stack (wire : mate (erase g) sink = some (.port n 0))
    (tag : label (erase g) n = some .dupPos) (found : keyAt g n = some key) (empty : st key = []) :
    blockedAt g (k + 1) env st sink = true := by
  have stuck : view (erase g) sink = .stuck := by
    simp only [view,wire,tag]
    rfl
  simp [blockedAt,stuck,wire,tag,found,empty]

theorem clear_of_read (seen : keyedRead g m env st sink = some t) (k : Nat) :
    blockedAt g k env st sink = false := by
  induction m generalizing env st sink t k with
  | zero => contradiction
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases v : view (erase g) sink <;> simp only [keyedRead,v] at seen <;> simp only [blockedAt,v]
      case binder n =>
        obtain ⟨_,hit,_⟩ := Option.map_eq_some_iff.mp seen
        simp [hit]
      case abstraction n =>
        obtain ⟨_,hit,_⟩ := Option.map_eq_some_iff.mp seen
        exact ih hit k
      case application f x =>
        obtain ⟨_,left,rest⟩ := Option.bind_eq_some_iff.mp seen
        obtain ⟨_,right,_⟩ := Option.bind_eq_some_iff.mp rest
        simp [ih left k,ih right k]
      case follow out =>
        cases out with
        | pin => contradiction
        | port n s =>
          cases s with
          | succ => contradiction
          | zero =>
            obtain ⟨key,found,read⟩ := Option.bind_eq_some_iff.mp seen
            simpa only [found] using ih read k
      case stuck =>
        split at seen <;> try contradiction
        next n matched =>
          obtain ⟨_,guarded,tail⟩ := Option.bind_eq_some_iff.mp seen
          obtain ⟨key,found,last⟩ := Option.bind_eq_some_iff.mp tail
          have tag : label (erase g) n == some .dupPos := by
            cases eq : (label (erase g) n == some .dupPos) <;> simp_all [guard]
          rw [matched]
          simp only [tag,if_true,found]
          cases bits : st key with
          | nil => simp [bits] at last
          | cons bit rest =>
            simp only [bits] at last
            exact ih last k

theorem all_fuels_none (blocked : blockedAt g k env st sink = true) (m : Nat) :
    keyedRead g m env st sink = none := by
  cases seen : keyedRead g m env st sink with
  | none => rfl
  | some t => exact False.elim (Bool.noConfusion (blocked.symm.trans (clear_of_read seen k)))

theorem not_reads (blocked : blockedAt raw k [] (fun _ => []) (.pin 0) = true) (t : Term) :
    ¬ GroupedKeyedObservation.Reads (graphOf raw) t := by
  rintro ⟨m,read⟩
  have some := GroupedKeyedObservation.raw_of_some read
  rw [all_fuels_none blocked m] at some
  contradiction

end S8S10.PortOrigin.KeyedReadObstruction
