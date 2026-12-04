import S8S10.NativePrefixPublicRead
import S8S10.NativeFrozenCleanup

namespace S8S10.PortOrigin.NativeReferenceObligations

open Schedule (Trace)
open SourceTableSemantics (Fires Reader)
open CompleteKeyReference (reader Reports)
open CompleteKeySpecification (Contract Halt)
open ScopedReferenceReading (reading projects)
open LampingPublicCriterion (retained TerminalGraph)

/-- A witness is a run of the scope reader on the displayed graph; the source
    is used only to check beta conversion of the returned normal value. -/
def scopedResult (t : Term) (graph : TerminalGraph) : Prop :=
  ∃ v fuel, NativeTerminalScopeBound.read graph fuel = some (LampingProjection.encode v) ∧
    v.normal = true ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v

theorem scopedResult_iff (ct : t.Closed) : scopedResult t g ↔ projects t g := by
  rw [ScopedReferenceReading.projects_iff ct]
  constructor
  · rintro ⟨v,k,seen,normal,conv⟩
    obtain ⟨z,left,right⟩ := (Term.churchRosser t v).mp conv
    cases right with
    | refl => exact ⟨v,⟨k,seen⟩,left,normal⟩
    | step edge _ => exact ((Term.normal_iff_no_beta _).mp normal _ edge).elim
  · rintro ⟨v,⟨k,seen⟩,red,normal⟩
    exact ⟨v,k,seen,normal,(Term.churchRosser t v).mpr ⟨v,red,.refl v⟩⟩

/-- The prefix must reach a whole net whose remaining active pairs are
    erasers. NativeFrozenCleanup supplies every completion and accounts for
    its physical interactions. -/
def reachesCleanup (R : Reader) (t : Term) : Prop :=
  ∃ fs r, Trace (Fires R t) fs (refInit allLAPP t) r ∧ NativeFrozenCleanup.onlyErasing r.net = true

/-- An equivalent form of the public reference obligations. All observations
    and the eraser test in these clauses are applied to actual native states.
    A finite standardizing witness only needs to reach the cleanup phase. -/
theorem contract_iff (D : Reports) : Contract D (reading.observe retained) ↔
    LampingReportAgreement.StableBindings (reader D) ReachableSourceReference.closedInputs ∧
    (∀ {A t fs r v}, t.Closed → Halt D A t fs r → ReadsRoot r.net v →
      Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
    (∀ {A t fs r}, t.Closed → Halt D A t fs r → (¬ ∃ v, ReadsRoot r.net v) →
      scopedResult t (retained r)) ∧
    (∀ {t u}, t.Closed → t.nextBeta = some u → reachesCleanup (reader D) u → reachesCleanup (reader D) t) := by
  rw [ScopedReferenceReading.contract_iff,NativePrefixPublicRead.terminal_clause_iff,NativeFrozenCleanup.expansion_iff]
  constructor
  · rintro ⟨sites,⟨ordinary,rest⟩,expand⟩
    exact ⟨sites,ordinary,fun ct stop unread => (scopedResult_iff ct).mpr (rest ct stop unread),expand⟩
  · rintro ⟨sites,ordinary,rest,expand⟩
    exact ⟨sites,⟨ordinary,fun ct stop unread => (scopedResult_iff ct).mp (rest ct stop unread)⟩,expand⟩

end S8S10.PortOrigin.NativeReferenceObligations
