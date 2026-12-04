import S8S10.DemandTransparentRead
import S8S10.FanContextCore

/-! Executable keyed readback without the classical adequacy layer. The same
names and definitions are imported by the existing adequacy proofs. -/
namespace S8S10.PortOrigin.NativeOrdinaryComponentRead

/-- Interpret one physical native socket, with the two demand ports transparent. -/
def classify (tag : Option Tag) (n slot : Nat) : Readback.View :=
  match tag,slot with
  | some .lam,0 => .abstraction n
  | some .lam,1 => .binder n
  | some .app,2 => .application (.port n 0) (.port n 1)
  | some .lapp,0 => .application (.port n 2) (.port n 1)
  | some .dupNeg,1 | some .dupNeg,2 => .follow (.port n 0)
  | some .frc,0 | some .nfrcPos,0 | some .nfrcNeg,0 => .follow (.port n 1)
  | some .frc,1 | some .nfrcPos,1 | some .nfrcNeg,1 => .follow (.port n 0)
  | _,_ => .stuck

end S8S10.PortOrigin.NativeOrdinaryComponentRead

namespace S8S10.PortOrigin.NativeBalancedFanRead

open NativeOrdinaryComponentRead (classify)
open FanContext (push)

variable [DecidableEq K]

def setStack (st : FanContext.Context K) (key : K) (s : List Bool) : FanContext.Context K :=
  fun k => if k = key then s else st k

def action (entry : Option (Tag × K)) (n slot : Nat) (st : FanContext.Context K) :
    S8S10.Readback.View × FanContext.Context K :=
  match entry,slot with
  | some (.dupNeg,key),1 => (.follow (.port n 0),push key false st)
  | some (.dupNeg,key),2 => (.follow (.port n 0),push key true st)
  | some (.dupPos,key),0 => match st key with
    | [] => (.stuck,st)
    | b :: tail => (.follow (.port n (if b then 2 else 1)),setStack st key tail)
  | lab,s => (classify (lab.map Prod.fst) n s,st)

/-- Tests only those physical lambda frames which are reached by a variable. -/
def positions (env : List Nat) (n : Nat) : List Nat :=
  env.zipIdx.filterMap fun (x,i) => if x = n then some i else none

/-- The lexical traversal is shared by raw native identifiers and their
    root-discovery numbering. A variable identifies a single physical frame. -/
def decode (step : S8S10.Endpoint → FanContext.Context K → S8S10.Readback.View × FanContext.Context K) :
    Nat → List Nat → FanContext.Context K → S8S10.Endpoint → Option Term
  | 0,_,_,_ => none
  | fuel+1,env,st,e =>
    let (v,next) := step e st
    match v with
    | .stuck => none
    | .binder n => match positions env n with | [i] => some (.var i) | _ => none
    | .abstraction n => (decode step fuel (n :: env) next (.port n 2)).map .lam
    | .application f a => (decode step fuel env next f).bind fun fn => (decode step fuel env next a).map (.app fn)
    | .follow p => decode step fuel env next p

/-- Inspect the original wire and resident producer before assigning any
    root-component numbers. The keyed stack is independent of node names. -/
def rawMove [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (e : Endpoint) (st : FanContext.Context K) :=
  match Readback.mate g e with
  | some (.port n s) => action ((Readback.label g n).map fun t => (t,key n t)) n s st
  | _ => (.stuck,st)

abbrev rawRead [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) := decode (rawMove g key)

end S8S10.PortOrigin.NativeBalancedFanRead
