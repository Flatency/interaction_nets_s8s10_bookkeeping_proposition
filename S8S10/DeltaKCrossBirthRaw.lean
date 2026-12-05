import S8S10.OriginalD0HaltResidual
import S8S10.DeltaKPhysical

/-! The actual cross-birth (10,15) contact has a local raw diagonal report.
Confirmation against other report families is intentionally not claimed. -/
namespace S8S10.PortOrigin.DeltaKCrossBirthRaw
open DeltaKPhysical (source s0 s4)
open FiniteSourceHistory (initial step run)
open Source (Addr)

def name := (ProducerBindingTransport.key s4 10 15).get (by decide +kernel)
theorem named : ProducerBindingTransport.key s4 10 15 = some name :=
  (Option.some_get _).symm

def window := (LampingBinderCut.window s0.net name).get (by decide +kernel)
theorem actual_window : LampingBinderCut.window s0.net name = some window :=
  (Option.some_get _).symm

def exposure := (ResidualInitialCut.read s0.net name (initial source)).get (by decide +kernel)
theorem actual_exposure : ResidualInitialCut.read s0.net name (initial source) = some exposure :=
  (Option.some_get _).symm

def rows := LampingSourceTableReader.markings exposure.next exposure.rows

theorem local_diagonal : LocalCutHistory.reports source s0.net name [[]] rows ∧
    BindingChoice.select rows = some true := by
  refine ⟨⟨window,[],initial source,exposure,actual_window, ?_,rfl,actual_exposure,rfl,rfl⟩,?_⟩
  · decide +kernel
  · decide +kernel

theorem raw_diagonal : GeneralPortReference.raw source s0.net name [[]] rows ∧
    BindingChoice.select rows = some true :=
  ⟨.inl (.inl (.inl (.inl (.inr local_diagonal.1)))),local_diagonal.2⟩

theorem initial_redexes : FiniteSourceHistory.redexAddresses (initial source) = [[]] := by
  decide +kernel

theorem first_step : step (initial source) [] = some exposure.next := rfl

theorem clear_after : LocalCutHistory.clear exposure.next (LocalCutHistory.origins window) = false := by
  decide +kernel

theorem local_prefix_nil
    (checked : LocalCutHistory.check (LocalCutHistory.origins window) (initial source) ps = true) :
    ps = [] := by
  cases ps with
  | nil => rfl
  | cons a tail =>
    obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨u,fire,next⟩ := (Option.any_eq_true ..).mp h
    have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨u,fire⟩
    rw [initial_redexes,List.mem_singleton] at mem
    subst a
    cases Option.some.inj (first_step.symm.trans fire)
    have clr : LocalCutHistory.clear exposure.next (LocalCutHistory.origins window) = true := by
      cases tail with
      | nil => exact next
      | cons => exact (Bool.and_eq_true_iff.mp next).1
    rw [clear_after] at clr
    contradiction

theorem local_report_fixed (reported : LocalCutHistory.reports source s0.net name ps table) :
    ps = [[]] ∧ table = rows := by
  obtain ⟨old,pre,s,e,found,checked,ran,hit,path,cells⟩ := reported
  cases Option.some.inj (actual_window.symm.trans found)
  obtain rfl := local_prefix_nil checked
  cases ran
  cases Option.some.inj (actual_exposure.symm.trans hit)
  exact ⟨path,cells⟩

theorem local_no_cross : ¬ PositiveReportSupport.OffDiagonal LocalCutHistory.reports source s0.net name := by
  rintro ⟨ps,table,reported,i,j,off,occupied⟩
  rw [(local_report_fixed reported).2] at occupied
  cases i <;> cases j
  · exact off rfl
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding rows false true) occupied
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding rows true false) occupied
  · exact off rfl

end S8S10.PortOrigin.DeltaKCrossBirthRaw
