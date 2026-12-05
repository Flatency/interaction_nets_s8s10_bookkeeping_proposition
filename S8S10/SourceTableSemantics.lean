import S8S10.SourceTableSemanticsCore
import S8S10.NativeProducerJoin

namespace S8S10.PortOrigin.SourceTableSemantics

open Schedule (Trace Steps)
open FrontCopyFanHistory (compareRequests)
open TraceSourceJoin (contacts)
open HistoryOracle (LiveFan)
open ProducerBindingTransport (key)
open SocketCausality (atNode)

/-- Conditions used to simulate a reader with FrontCopy and transfer its
    evidence to residuals. These are separate from the firing relation. -/
structure Compatible (R : Reader) : Prop where
  agrees : ∀ {A t k r p n xs rows b}, t.Closed →
    Steps (RefStep compareRequests) k (refInit A t) r →
    R t r p n xs rows → BindingChoice.select rows = some b → compareRequests r p n = b
  named : ∀ {A t k r p n xs rows b}, t.Closed →
    Steps (RefStep compareRequests) k (refInit A t) r →
    R t r p n xs rows → BindingChoice.select rows = some b → (key r p n).isSome = true
  transport : ∀ {A t k j r u p n a b xs rows}, t.Closed →
    Steps (RefStep compareRequests) k (refInit A t) r → Steps (RefStep compareRequests) j (refInit A t) u →
    LiveFan r p n → LiveFan u a b →
    atNode r p .dupPos = atNode u a .dupPos → atNode r n .dupNeg = atNode u b .dupNeg →
    R t r p n xs rows → R t u a b xs rows

theorem Compatible.union (l : Compatible P) (h : Compatible Q) : Compatible (union P Q) where
  agrees ct pre read sel := read.elim (fun x => l.agrees ct pre x sel) (fun x => h.agrees ct pre x sel)
  named ct pre read sel := read.elim (fun x => l.named ct pre x sel) (fun x => h.named ct pre x sel)
  transport ct pre other live there pos neg read := read.imp
    (l.transport ct pre other live there pos neg) (h.transport ct pre other live there pos neg)

def Explained (R : Reader) (t : Term) (r : RefState) (fs : List Frame) : Prop :=
  ∀ c ∈ contacts r.past fs, Justifies R t c.state c.positive c.negative c.answer

private theorem cons_iff (step : RefFire o r f v) :
    Explained R t r (f :: fs) ↔
      (∀ b, f.action.pairing = some b → Justifies R t r f.positiveId f.negativeId b) ∧ Explained R t v fs := by
  have hist : v.past = f :: r.past := by cases step; rfl
  have net : f.before = r.net := by cases step; rfl
  cases h : f.action.pairing <;> simp [Explained,contacts,h,hist,net]

theorem realize (path : Trace (RefFire o) fs r u) (cert : Explained R t r fs) :
    Trace (Fires R t) fs r u := by
  induction path with
  | nil => exact .nil
  | cons step _ ih =>
    obtain ⟨head,tail⟩ := (cons_iff step).mp cert
    exact .cons (of_justified step head) (ih tail)

theorem explained_iff (ok : Compatible R) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) :
    Trace (Fires R t) fs r u ↔ Trace (RefFire compareRequests) fs r u ∧ Explained R t r fs := by
  constructor
  · intro path
    induction path generalizing k with
    | nil => exact ⟨.nil,by simp [Explained,contacts]⟩
    | cons edge _ ih =>
      obtain ⟨_,one⟩ := edge.1
      have step := SourcePrefixReplay.switch_step (other := compareRequests) one (by
        intro b bit
        obtain ⟨_,_,read,sel⟩ := edge.2 b bit
        exact ok.agrees ct pre read sel)
      obtain ⟨rest,windows⟩ := ih (pre.snoc ⟨_,step⟩)
      exact ⟨.cons step rest,(cons_iff step).mpr ⟨edge.2,windows⟩⟩
  · rintro ⟨path,windows⟩
    exact realize path windows

end S8S10.PortOrigin.SourceTableSemantics
