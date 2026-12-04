import S8S10.SpreadCopyExample

namespace S8S10.PortOrigin.SpreadCopyCompletion

open SpreadCopyExample (closed work nf)
open NestedSpreadExample (source)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Terminal)

theorem terminal_read (run : Steps (RefStep compareRequests) k (refInit A source) r)
    (stop : Terminal (RefStep compareRequests) r) :
    k = work A ∧ ∀ v, AmbientCopySpec.reference.denotes r v ↔ nf = v := by
  obtain ⟨h,path,final,meaning,_,_⟩ := SpreadCopyExample.all_maximal A
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨g,other,rel⟩ := sim.replay_length FrontCopyMachine.commit_visible (sim.initial A source closed) run
  have ends := sim.coupled_halt FrontCopyMachine.commit_visible rel stop
  obtain ⟨rfl,len⟩ := (Schedule.randomDescent sim.diamond path final).1 other ends
  exact ⟨len,fun _ => (sim.observe rel ends _).symm.trans (meaning _)⟩

theorem driver_sound (found : ReferenceDriver.finish? compareRequests k (refInit A source) = some r) :
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta source = Quot.mk Term.Beta v := by
  obtain ⟨⟨_,_,run⟩,stop⟩ := ReferenceDriver.sound found
  exact ⟨nf,((terminal_read run stop).2 _).mpr rfl,
    (Term.churchRosser ..).mpr ⟨_,SpreadCopyExample.normal.1,.refl _⟩⟩

theorem bounded (A : Placement) : FrontCopyFanRefinement.BoundedCopies A source := by
  obtain ⟨r,_,done_,_⟩ := SpreadCopyExample.finish A
  exact (FrontCopyFanRefinement.halt_iff_bounded_copies closed A).mp ⟨_,r,done_⟩

def Remaining : Prop :=
  (∀ {A t k r}, t.Closed → (∃ u, t.Beta u) → ¬ ResidualSourceSpec.Discharged A t →
    ¬ NamedSourceObligations.Known (refInit A t) → t ≠ NestedProjectionMeeting.source → ¬ LazyNormalSourceSpec.Known t →
    t ≠ source → ReferenceDriver.finish? compareRequests k (refInit A t) = some r →
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
  (∀ {t : Term}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) → (∃ v, t.NormalFormOf v) →
    t ≠ ThreeUseLocalDomain.source → t ≠ NestedProjectionMeeting.source → ¬ LazyNormalSourceSpec.Known t →
    t ≠ source → FrontCopyFanRefinement.BoundedCopies allLAPP t)

theorem remaining_iff : LazyNormalSourceSpec.Remaining ↔ Remaining := by
  constructor
  · rintro ⟨convert,bound⟩
    exact ⟨fun ct red old named proj known _ found => convert ct red old named proj known found,
      fun ct aff red normal old proj known _ => bound ct aff red normal old proj known⟩
  · rintro ⟨convert,bound⟩
    constructor
    · intro A t k r ct red old named proj known found
      by_cases eq : t = source
      · subst t; exact driver_sound found
      · exact convert ct red old named proj known eq found
    · intro t ct aff red normal old proj known
      by_cases eq : t = source
      · subst t; exact bounded allLAPP
      · exact bound ct aff red normal old proj known eq

theorem reference_meets_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (outside : NestedSpreadSpec.Outside remaining) :
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend (NestedSpreadSpec.extend remaining)))
      (ResidualSourceSpec.reference provide (ForkChainSpec.extend (NestedProjectionSpec.extend (NestedSpreadSpec.extend remaining))))
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ Remaining :=
  (NestedSpreadSpec.reference_meets_iff provide outside).trans remaining_iff

end S8S10.PortOrigin.SpreadCopyCompletion
