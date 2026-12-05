import S8S10.FanJointWitnessCore
import S8S10.BindingChoice
import S8S10.ReferenceSource

namespace S8S10.PortOrigin.SourceTableSemantics

open Schedule (Trace)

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

end S8S10.PortOrigin.SourceTableSemantics
