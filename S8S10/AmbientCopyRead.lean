import S8S10.FrontCopySoundnessTest

namespace S8S10.PortOrigin.AmbientCopyRead

open GroupedRequestOrigins (History Request)
open GroupedRequestMachine (Node erase)
open GroupedStackOrder (Key)

/-- The enclosing lambda records contain the copy edges crossed in reaching
    those syntax objects. A branch is identified by its whole group of uses. -/
def hasEdge (owner : History) (uses : List Source.Addr) : History → Bool
  | .source _ => false
  | .copy parent sites obj => (parent == owner && sites == uses) || hasEdge owner uses obj

def relative (ambient : List History) : History → History
  | .source p => .source p
  | .copy owner sites obj =>
    if ambient.any (hasEdge owner sites) then relative ambient obj else .copy owner sites obj

def fromEnclosing (q : Request) : History → Option Bool
  | .source _ => none
  | .copy owner uses obj =>
    if owner == q.owner && !uses.isEmpty then
      match uses.all q.uses.first.contains, uses.all q.uses.second.contains with
      | true,false => some false
      | false,true => some true
      | _,_ => fromEnclosing q obj
    else fromEnclosing q obj

def record (g : Net Node) (n : Nat) : GroupedRequestMachine.Record := do
  let .core _ data ← g.nodes.lookup n | none
  data

def enclosing (g : Net Node) (env : List Nat) : List History :=
  env.filterMap fun n => do
    let some (.syntax h) := record g n | none
    return h

/-- Resolve a positive fan by its pending branch, or by the use group
    recorded at an enclosing lambda. Both sources use terminal records. -/
def pop (q : Request) (ambient : List History) (st : FanContext.Context Key) :
    Option (Bool × FanContext.Context Key) :=
  let key := (relative ambient q.owner,q.cut)
  match st key with
  | bit :: rest => some (bit,fun j => if j = key then rest else st j)
  | [] => (ambient.findSome? (fromEnclosing q)).map (fun bit => (bit,st))

def read (g : Net Node) : Nat → List Nat → FanContext.Context Key → Endpoint → Option Term
  | 0,_,_,_ => none
  | k+1,env,st,sink => do
    let bare := erase g
    match Readback.view bare sink with
    | .binder n => (env.finIdxOf? n).map (fun i => .var i.val)
    | .abstraction n => return .lam (← read g k (n::env) st (.port n 2))
    | .application l r => return .app (← read g k env st l) (← read g k env st r)
    | .follow (.port n 0) =>
      let q ← (record g n).bind GroupedRequestOrigins.Label.request
      let key := (relative (enclosing g env) q.owner,q.cut)
      read g k env (FanContext.push key (GroupedStackOrder.branch bare sink) st) (.port n 0)
    | .follow _ => none
    | .stuck =>
      let some (.port n 0) := Readback.mate bare sink | none
      guard (Readback.label bare n == some .dupPos)
      let q ← (record g n).bind GroupedRequestOrigins.Label.request
      let (bit,rest) ← pop q (enclosing g env) st
      read g k env rest (.port n (if bit then 2 else 1))

theorem fuel_mono (seen : read g k env st sink = some t) (more : k ≤ m) :
    read g m env st sink = some t := by
  induction k generalizing m env st sink t with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have le := Nat.le_of_succ_le_succ more
    cases how : Readback.view (erase g) sink <;> simp only [read,how] at seen ⊢
    case binder n => exact seen
    case abstraction n =>
      obtain ⟨b,ok,last⟩ := Option.bind_eq_some_iff.mp seen
      exact Option.bind_eq_some_iff.mpr ⟨b,ih ok le,last⟩
    case application f x =>
      obtain ⟨l,fn,rest⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨r,arg,last⟩ := Option.bind_eq_some_iff.mp rest
      simpa [ih fn le,ih arg le] using (Option.some.inj last)
    case follow out =>
      cases out with
      | pin => contradiction
      | port n s => cases s with
        | succ => contradiction
        | zero =>
          obtain ⟨q,found,ok⟩ := Option.bind_eq_some_iff.mp seen
          exact Option.bind_eq_some_iff.mpr ⟨q,found,ih ok le⟩
    case stuck =>
      split at seen <;> try contradiction
      next n eq =>
        obtain ⟨_,tag,rest⟩ := Option.bind_eq_some_iff.mp seen
        obtain ⟨q,found,rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨⟨b,tails⟩,popped,ok⟩ := Option.bind_eq_some_iff.mp rest
        exact Option.bind_eq_some_iff.mpr ⟨_,tag,Option.bind_eq_some_iff.mpr ⟨q,found,
          Option.bind_eq_some_iff.mpr ⟨(b,tails),popped,ih ok le⟩⟩⟩

open FrontCopySoundnessTest (terminalNet normalForm)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem terminal_read : read terminalNet 80 [] (fun _ => []) (.pin 0) = some normalForm := by
  decide +kernel

theorem only_normal_form (hit : read terminalNet k [] (fun _ => []) (.pin 0) = some v) :
    FrontCopySoundnessTest.source.NormalFormOf v := by
  have eq := (fuel_mono hit (Nat.le_max_left k 80)).symm.trans
    (fuel_mono terminal_read (Nat.le_max_right k 80))
  exact (Option.some.inj eq).symm ▸ FrontCopySoundnessTest.normalizes

end S8S10.PortOrigin.AmbientCopyRead
