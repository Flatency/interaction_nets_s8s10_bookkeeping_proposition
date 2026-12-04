import S8S10.CompleteMeetingKeysCore

namespace S8S10.PortOrigin.LampingReadbackConstruction

open CompiledSiteNames (Name)
open TotalProducerHistory (Tree)

def nativeFan (a : Tag) : Bool := a == .dupPos || a == .dupNeg

inductive ForkKey where
  | input (name : Name)
  | copy (outer : ForkKey) (branch : Bool) (inner : ForkKey)
  deriving DecidableEq, Repr

/-- Interpret the two parent records of a fan. A sole moving fan keeps its
key. A COMM uses its actual RHS slot to distinguish copied objects from
propagated fronts. The front flag follows the native residual request rule. -/
def fork : Tree Name → Option (ForkKey × Bool)
  | .input (.site addr (.fork route)) => some (.input (.site addr (.fork route)),false)
  | .input _ => none
  | .output action slot pos neg =>
    match action.pairing with
    | some true => none
    | some false => do
      let (outer,_) ← fork pos
      let (inner,front) ← fork neg
      match slot with
      | 0 | 1 => return (if front then inner else .copy outer (slot == 1) inner,front)
      | 2 | 3 => return (outer,true)
      | _ => none
    | none =>
      if action.positive = .dupPos then (fork pos).map (fun p => (p.1,true))
      else if action.negative = .dupNeg then (fork neg).map (fun n => (n.1,true))
      else none

end S8S10.PortOrigin.LampingReadbackConstruction
