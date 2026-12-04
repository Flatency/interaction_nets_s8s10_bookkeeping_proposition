import S8S10.MixedLateBinding

namespace S8S10.PortOrigin.MixedOpenPorts

open MixedLateBinding (meeting binderPath varPath)
open GroupedRequestMachine (erase)
open Source (Addr)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Pin zero stays at the root. The next four pins terminate, in order,
    the two positive and the two negative participant's auxiliary wires. -/
inductive Socket where
  | positive (side : Bool)
  | negative (side : Bool)
  deriving DecidableEq, Repr

def Socket.endpoint : Socket → Endpoint
  | .positive false => .pin 1
  | .positive true  => .pin 2
  | .negative false => .pin 3
  | .negative true  => .pin 4

private def detach (p n : Nat) (e : Endpoint) : Option Endpoint := do
  let .port id k := e | return e
  let socket := if id = p then Socket.positive else Socket.negative
  if id ≠ p && id ≠ n then return e
  match k with
  | 1 => return (socket false).endpoint
  | 2 => return (socket true).endpoint
  | _ => none

def cut (g : Net Tag) (p n : Nat) : Net Tag :=
  ⟨g.nodes.filter (fun x => x.1 != p && x.1 != n),g.wires.filterMap fun (a,b) => do
    return (← detach p n a,← detach p n b)⟩

def context := cut (erase meeting) 93 82

theorem context_wellFormed : context.WellFormed nativeSignature [.neg,.neg,.neg,.pos,.pos] := by
  decide +kernel

/-- Follow only the single wire on each side of a unary demand cell. -/
def acrossDemand (g : Net Tag) (tag : Tag) (sink : Endpoint) : Option Endpoint := do
  let some (.port n 1) := Readback.mate g sink | none
  guard (Readback.label g n == some tag)
  Readback.mate g (.port n 0)

inductive Head where
  | lam (n : Nat)
  | app
  | var (n : Nat)
  | boundary (sink : Endpoint)
  deriving DecidableEq, Repr

structure Hit where
  head : Head
  env : List Nat
  deriving DecidableEq, Repr

/-- Follow the syntax address in the open context. At a positive fan
    enumerate both exits, without a key, stack or pairing. Fuel exhaustion
    on either branch aborts the entire enumeration. -/
def survey (g : Net Tag) : Nat → Addr → List Nat → Endpoint → Option (List Hit)
  | 0,_,_,_ => none
  | fuel+1,path,env,sink =>
    let finish := fun h => some (if path.isEmpty then [⟨h,env⟩] else [])
    match Readback.view g sink with
    | .abstraction n => match path with
      | .body :: tail => survey g fuel tail (n::env) (.port n 2)
      | _ => finish (.lam n)
    | .application f x => match path with
      | .fn :: tail => survey g fuel tail env f
      | .arg :: tail => survey g fuel tail env x
      | _ => finish .app
    | .binder n => finish (.var n)
    | .follow next => survey g fuel path env next
    | .stuck =>
      match Readback.mate g sink with
      | some (.port n 0) =>
        if Readback.label g n == some .dupPos then do
          return (← survey g fuel path env (.port n 1)) ++ (← survey g fuel path env (.port n 2))
        else finish (.boundary sink)
      | _ => finish (.boundary sink)

theorem survey_mono (found : survey g k path env sink = some hits) (enough : k ≤ m) :
    survey g m path env sink = some hits := by
  induction k generalizing m path env sink hits with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have le := Nat.le_of_succ_le_succ enough
    cases v : Readback.view g sink <;> simp only [survey,v] at found ⊢
    case abstraction =>
      cases path with
      | nil => exact found
      | cons b tail => cases b <;> first | exact found | exact ih found le
    case application =>
      cases path with
      | nil => exact found
      | cons b tail => cases b <;> first | exact found | exact ih found le
    case binder => exact found
    case follow => exact ih found le
    case stuck =>
      cases wire : Readback.mate g sink with
      | none => simpa only [wire] using found
      | some e =>
        cases e with
        | pin => simpa only [wire] using found
        | port n slot =>
          cases slot with
          | succ => simpa only [wire] using found
          | zero =>
            cases isFan : (Readback.label g n == some .dupPos) with
            | false => simpa only [wire,isFan,Bool.false_eq_true,if_false] using found
            | true =>
              simp only [wire,isFan,if_true] at found ⊢
              obtain ⟨left,hl,rest⟩ := Option.bind_eq_some_iff.mp found
              obtain ⟨right,hr,done_⟩ := Option.bind_eq_some_iff.mp rest
              exact Option.bind_eq_some_iff.mpr ⟨_,ih hl le,Option.bind_eq_some_iff.mpr ⟨_,ih hr le,done_⟩⟩

def atPath (path : Addr) := survey context 24 path [] (.pin 0)

def binderId (row : Bool) := if row then 95 else 98
def boundarySink (col : Bool) : Endpoint := .port (if col then 87 else 90) 2

/-- Both exits were inspected. At each requested binder position the
    open context offers one lambda and one demand boundary. -/
theorem binder_candidates (row : Bool) :
    atPath (binderPath row) = some [⟨.lam (binderId row),[18]⟩,⟨.boundary (boundarySink row),[18]⟩] := by
  cases row <;> decide +kernel

/-- The source variable position lies under exactly the requested lambda.
    Its two candidate heads consist of another lambda and a demand boundary. -/
theorem variable_candidates (row col : Bool) :
    atPath (varPath row col) = some
      [⟨.lam (binderId col),[binderId row,18]⟩,⟨.boundary (boundarySink col),[binderId row,18]⟩] := by
  cases row <;> cases col <;> decide +kernel

theorem binder_socket (row : Bool) :
    acrossDemand context .nfrcPos (.port (binderId row) 1) = some (Socket.positive row).endpoint := by
  cases row <;> decide +kernel

theorem variable_socket (col : Bool) :
    acrossDemand context .nfrcNeg (boundarySink col) = some (Socket.negative col).endpoint := by
  cases col <;> decide +kernel

end S8S10.PortOrigin.MixedOpenPorts
