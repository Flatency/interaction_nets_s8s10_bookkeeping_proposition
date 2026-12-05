import S8S10.CompleteKeyReferenceCore
namespace S8S10.PortOrigin.CompleteKeyDecisions
open CompleteKeyReference (Reports reader)
open CompleteMeetingKeys (Key key vertex)
open SourceTableSemantics (Justifies Fires)
def Selects (D : Reports) (t : Term) (g : Net Tag) (k : Key) (d : Bool) : Prop :=
  ∃ xs w, D t g k xs w ∧ BindingChoice.select w = some d

theorem at_key (id : key t r p n = some k) :
    Justifies (reader D) t r p n d ↔ Selects D t r.initialNet k d := by
  simp only [Justifies,reader,Selects,id,Option.some.injEq,exists_eq_left']

/-- This comparison belongs to the reference specification. Checking an
    arbitrary proof-side reporting relation is not a local BK algorithm. -/
noncomputable def choose (D : Reports) (t : Term) (g : Net Tag) :
    Option (TotalProducerHistory.Tree CompiledSiteNames.Name) → Option (TotalProducerHistory.Tree CompiledSiteNames.Name) → Bool := by
  classical
  exact fun a b => match a,b with
    | some p,some n => decide (Selects D t g (p,n) true)
    | _,_ => false

noncomputable def fixed (D : Reports) (A : Placement) (t : Term) : Oracle := fun r p n =>
  let g := compileRoot A t
  let seed := CompiledSiteNames.seed (SourcePlacementRecovery.fromGraph g) t
  choose D t g (TotalProducerHistory.extract seed g r.past p .dupPos)
    (TotalProducerHistory.extract seed g r.past n .dupNeg)

end S8S10.PortOrigin.CompleteKeyDecisions
