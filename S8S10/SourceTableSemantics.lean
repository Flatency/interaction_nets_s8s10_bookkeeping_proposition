import S8S10.NativeProducerJoin

namespace S8S10.PortOrigin.SourceTableSemantics

open Schedule (Trace Steps)
open FrontCopyFanHistory (compareRequests)
open TraceSourceJoin (contacts)
open HistoryOracle (LiveFan)
open ProducerBindingTransport (key)
open SocketCausality (atNode)

/-- The four auxiliary ports are inspected in a chosen finite marked
    development. Rows retain both variable and binder marks. -/
abbrev Reader := Term → RefState → Nat → Nat → List Source.Addr → FanJointWitness.Cells → Prop

def union (P Q : Reader) : Reader := fun t r p n xs rows =>
  P t r p n xs rows ∨ Q t r p n xs rows

def Justifies (R : Reader) (t : Term) (r : RefState) (p n : Nat) (b : Bool) :=
  ∃ xs rows, R t r p n xs rows ∧ BindingChoice.select rows = some b

def Fires (R : Reader) (t : Term) (r : RefState) (f : Frame) (u : RefState) : Prop :=
  (∃ b : Bool, RefFire (fun _ _ _ => b) r f u) ∧
  ∀ b, f.action.pairing = some b → Justifies R t r f.positiveId f.negativeId b

theorem of_justified (step : RefFire o r f u)
    (windows : ∀ b, f.action.pairing = some b → Justifies R t r f.positiveId f.negativeId b) :
    Fires R t r f u := by
  refine ⟨?_,windows⟩
  cases step with
  | @fire i j a b rhs active rule => exact ⟨_,RefFire.fire active rule⟩

theorem mono_trace {P Q : Reader}
    (inc : ∀ {t r p n xs rows}, P t r p n xs rows → Q t r p n xs rows)
    (tr : Trace (Fires P t) fs r u) : Trace (Fires Q t) fs r u := by
  induction tr with
  | nil => exact .nil
  | cons e _ ih =>
    refine .cons ⟨e.1,?_⟩ ih
    intro b atFan
    obtain ⟨xs,rows,read,select⟩ := e.2 b atFan
    exact ⟨xs,rows,inc read,select⟩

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
