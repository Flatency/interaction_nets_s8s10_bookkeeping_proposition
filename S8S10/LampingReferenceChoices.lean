import S8S10.RepeatedLampingFamily
import S8S10.OpenLampingFamily
import S8S10.FiniteHistoryOracle

namespace S8S10.PortOrigin.LampingReferenceChoices

open LampingProjection (FamilyAccess encode)

/-- For either native patch, the reference specification is equivalent
    to preserving bindings in *every* realization of this family stage. -/
theorem repeated (stage : FamilyAccess (encode RepeatedSource.source) (encode RepeatedSource.afterOuter.erase)
    (encode RepeatedLampingFamily.developed.erase) members before after_)
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r) (pair : RepeatedRecognition.Exposes r p n i) :
    HistoryOracle.SupportedChoice r p n d ↔ PreservesBinding (RepeatedLampingFamily.PinBinds after_ r p r n) d := by
  rw [← HistoryOracle.query_iff pre,HistoryOracle.query_at_repeated pre pair]
  have cells (l j : Bool) : RepeatedLampingFamily.PinBinds after_ r p r n l j ↔ l = j := by
    simpa using RepeatedLampingFamily.pin_binds_iff (l := l) (j := j) stage.after_matches pre pair pre pair
  cases d with
  | true => simp [PreservesBinding,cells,Patch.supports_ann]
  | false =>
    constructor
    · intro h; cases h
    · intro h
      cases (cells false true).mp ((h false true).mp (Patch.supports_comm ..))

theorem open_crossing (stage : FamilyAccess (encode Source.openSource) (encode OpenLampingFamily.afterOuter.erase)
    (encode Source.developed) members before after_)
    (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) :
    HistoryOracle.SupportedChoice r p n d ↔
      PreservesBinding (fun i j => ∃ v b, OpenLampingFamily.PortWire after_ r p n i j v b) d := by
  rw [← HistoryOracle.query_iff pre,HistoryOracle.query_at_open pre first live]
  have cells (i j : Bool) : ∃ v b, OpenLampingFamily.PortWire after_ r p n i j v b :=
    ⟨_,_,(OpenLampingFamily.exact_wire stage.after_matches pre first live).mpr rfl⟩
  cases d with
  | false => simp [PreservesBinding,cells,Patch.supports_comm]
  | true =>
    constructor
    · intro h; cases h
    · intro h
      exact False.elim ((by decide : ¬ Patch.supports true false true = true)
        ((h false true).mpr (cells false true)))

end S8S10.PortOrigin.LampingReferenceChoices
