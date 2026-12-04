import S8S10.GeneralPortProfile
import S8S10.GateBaseFrontier

namespace S8S10.PortOrigin.GeneralPortAllPlacements

open GroupedSelfLive (src)
open GatePlacementCoverage (core table)
open GeneralPortReference (meaning)
open SourceReportSchedules (Selects)

/-- A decoded entry is justified by source-window incidence and history.
    On this input the remaining entries are a binder birth or an initial
    common cut. A successful driver run by itself proves none of these
    source facts. -/
theorem choices (A : Placement) : ∀ e ∈ table (core A), ∃ k, e.1 = some k ∧
    ∀ b, Selects meaning src (compileRoot A src) k b ↔ b = e.2 := by
  rintro ⟨id_,d⟩ mem
  obtain ⟨k,rfl⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp (GatePlacementCoverage.table_properties (core A)).2.2 _ mem)
  refine ⟨k,rfl,?_⟩
  cases got : PortHistoryDecoder.decode (compileRoot A src) k with
  | some q => exact GeneralPortProfile.selected mem got
  | none =>
    have missing : (some k,d) ∈ (table (core A)).filter (GeneralPortProfile.missing A) :=
      List.mem_filter.mpr ⟨mem,by simp [GeneralPortProfile.missing,GeneralPortAuditData.missing,got]⟩
    rw [GeneralPortProfile.frontier] at missing
    have yes := GateBaseFrontier.selected A missing
    exact GeneralPortReference.preserve yes (fun _ ⟨_,_,h,_⟩ => PortHistorySelection.no_decode got h)



end S8S10.PortOrigin.GeneralPortAllPlacements
