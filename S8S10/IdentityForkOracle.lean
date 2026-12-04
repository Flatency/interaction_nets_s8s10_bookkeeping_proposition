import S8S10.IdentityForkRecognition
import S8S10.IdentityForkSourceTable
import S8S10.LambdaSiblingDecision
import S8S10.NormalInputReadback

namespace S8S10.PortOrigin.IdentityForkOracle

open Schedule (Steps Trace)
open IdentityForkRecognition (locate)
open IdentityForkSourceTable (defaultTable)
open FrontCopyFanHistory (compareRequests)

/-- The extra partial query evaluates the four source cells before choosing
    a patch. An unknown occurrence has no answer. -/
def query (r : RefState) (p n : Nat) : Option Bool := do
  let (cut,d) ← locate r p n
  BindingChoice.select (defaultTable r cut d)

/-- The native geometry, lexical decision and candidate's local comparison
    refer to one occurrence on the supplied run, even with intervening COMM. -/
theorem classified (closed : t.Closed) (run : Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some (cut,d)) :
    HistoryOracle.LiveFan r p n ∧
    (∀ bit, PreservesBinding (BindingChoice.binding (defaultTable r cut d)) bit ↔ bit = true) ∧
    query r p n = some true ∧ compareRequests r p n = true := by
  obtain ⟨pre,f,delay,s,u,start,spread,tail,lam,dup,rfl,rfl,away,_,wire,_,fork,owner,redex⟩ :=
    IdentityForkRecognition.located closed run hit
  have choice := IdentityForkSourceTable.default_select closed run fork owner redex
  exact ⟨LambdaSiblingDecision.active closed start.steps spread lam dup wire tail away,
    ((BindingChoice.select_eq_some_iff ..).mp choice).2,by simp [query,hit,choice],
    LambdaSiblingDecision.ann closed start.steps spread lam dup tail away⟩

def combined (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (r : RefState) (p n : Nat) :=
  (HistoryOracle.queryWith provide r p n).orElse fun _ => query r p n

/-- The old and new queries agree on their overlap on candidate executions. -/
theorem combined_answer (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (closed : t.Closed) (run : Steps (RefStep compareRequests) k (refInit A t) r) :
    combined provide r p n = some bit ↔
      ((HistoryOracle.locate r p n).isSome ∨ (locate r p n).isSome) ∧ compareRequests r p n = bit := by
  cases old : HistoryOracle.locate r p n with
  | some s =>
    have registered := (HistoryOracle.locate_iff run).mp old
    have select := (HistoryOracle.queryWith_iff provide run).mpr (RepeatedGridReplay.supported .frontCopy run registered)
    change HistoryOracle.queryWith provide r p n = some (compareRequests r p n) at select
    simp [combined,select]
  | none =>
    have empty : HistoryOracle.queryWith provide r p n = none := by simp [HistoryOracle.queryWith,old]
    cases atFork : locate r p n with
    | none => simp [combined,empty,query,atFork]
    | some data =>
      obtain ⟨cut,d⟩ := data
      obtain ⟨_,_,selected,localBit⟩ := classified closed run atFork
      simp [combined,empty,selected,localBit]

/-- A source relation on this class, with the remaining relation restricted
    to inputs on which neither source recognition procedure applies. -/
def extend (remaining : Paired) : Paired := fun r p n =>
  match locate r p n with
  | some (cut,d) => PreservesBinding (BindingChoice.binding (defaultTable r cut d)) true
  | none => remaining r p n

def Outside (remaining : Paired) : Prop :=
  ∀ {A t k r p n}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) →
    Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
    HistoryOracle.locate r p n = none → locate r p n = none →
    (compareRequests r p n = true ↔ remaining r p n)

theorem outside_iff : SourceOracleCompletion.Outside (extend remaining) compareRequests ↔ Outside remaining := by
  rw [NormalInputReadback.outside_iff]
  constructor
  · intro h _ _ _ _ _ _ ct aff redex run live old absent
    simpa [extend,absent] using h ct aff redex run live old
  · intro h A t k r p n ct aff redex run live old
    cases seen : locate r p n with
    | none => simpa [extend,seen] using h ct aff redex run live old seen
    | some pair =>
      obtain ⟨cut,d⟩ := pair
      obtain ⟨_,valid,_,bit⟩ := classified ct run seen
      simp [extend,seen,bit,(valid true).mpr rfl]

/-- Discharge the newly recognized class in the same public specification
    and keep its original charged reference and conservative placement. -/
theorem meets_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (outside : Outside remaining) :
    MeetsSpec (SourceOracleCompletion.meaning (extend remaining))
        (SourceOracleCompletion.oracle provide (extend remaining))
        FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
        (fun _ u => u) AmbientCopySpec.reference ↔
      (∀ {A t k r}, t.Closed → (∃ u, t.Beta u) →
        ReferenceDriver.finish? compareRequests k (refInit A t) = some r →
        ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t : Term}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) → (∃ v, t.NormalFormOf v) →
        FrontCopyFanRefinement.BoundedCopies allLAPP t) :=
  NormalInputReadback.meets_iff provide (outside_iff.mpr outside)

end S8S10.PortOrigin.IdentityForkOracle
