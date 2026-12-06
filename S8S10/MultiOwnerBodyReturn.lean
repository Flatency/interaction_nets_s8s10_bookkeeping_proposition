import S8S10.BodyReturnSourceCore
import S8S10.VariablePortReference

namespace S8S10.PortOrigin.MultiOwnerBodyReturn

open Development (Mark)
open Source (Addr subtermAt)
open FrozenSocketOrigins (Origin reqMarks locate)
open BodyReturnDomain (Focus)
open VariablePortReference (Ports)

/-- The two producer sockets identify which original syntax wire they transport.
    Do not restrict the binder of the variables below that wire. -/
def focus? (t : Term) (g : Net Tag) (pos neg : Origin) : Option Focus := do
  let .front (.node .app ap) 1 q := pos | none
  let .front (.node .lam lh) 1 v := neg | none
  let [app] := ap.marks | none
  let [owner] := lh.marks | none
  guard (app == (⟨owner.origin ++ [.body],owner.copies⟩ : Mark))
  let (a,.app) ← SocketCausality.resolve g (.application app.origin) | none
  let (l,.lam) ← SocketCausality.resolve g (.lambda owner.origin) | none
  guard (g.HasWire (.port a 2) (.port l 2))
  let some (.lam body) := subtermAt t owner.origin | none
  let .app _ _ := body | none
  let row ← reqMarks q
  let col ← reqMarks v
  guard (row.caller == col.caller)
  return ⟨row,col,owner,body⟩

def fromKey (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) : Option Focus := do
  focus? t g (← locate g k.1) (← locate g k.2)

def decode : VariablePortReference.Decoder := fun t g k => (fromKey t g k).map ports

def reports : SourceReportSchedules.Reports := fun t g k ps cells =>
  (∃ f, fromKey t g k = some f ∧ HasWindow t f) ∧
    VariablePortReference.reports decode t g k ps cells

theorem consistent : SourceReportSchedules.Consistent reports := by
  rintro t g k a b ⟨ps,rows,⟨_,l⟩,la⟩ ⟨qs,more,⟨_,r⟩,rb⟩
  exact VariablePortReference.consistent decode ⟨ps,rows,l,la⟩ ⟨qs,more,r,rb⟩

end S8S10.PortOrigin.MultiOwnerBodyReturn
