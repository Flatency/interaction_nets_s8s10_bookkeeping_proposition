import S8S10.NativeCommD0Shapes
import S8S10.LocalCutHistory

namespace S8S10.PortOrigin.NativeCommD0Local
open NativeCommBodyFixture (key object leftUse rightUse snapshot)
open NativeAnnLastWitness (source s0)
open FiniteSourceHistory (initial step run)
open Source (Addr)

def cut : Addr := [.body,.body,.body]
def window : LampingBinderCut.Window :=
  ⟨⟨⟨⟨[object],[leftUse]⟩,⟨[object],[rightUse]⟩⟩,
     ⟨⟨[object ++ [.body]],[leftUse]⟩,⟨[object ++ [.body]],[rightUse]⟩⟩⟩,.binder⟩

theorem actual_window : LampingBinderCut.window s0.net key = some window := rfl

theorem initial_redexes : FiniteSourceHistory.redexAddresses (initial source) = [cut] := by decide +kernel

theorem initial_step : step (initial source) cut = some snapshot := rfl

theorem clear_after : LocalCutHistory.clear snapshot (LocalCutHistory.origins window) = false := by decide +kernel

theorem local_prefix_nil (checked : LocalCutHistory.check (LocalCutHistory.origins window) (initial source) ps = true) : ps = [] := by
  cases ps with
  | nil => rfl
  | cons a tail =>
    obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨u,fire,next⟩ := (Option.any_eq_true ..).mp h
    have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨u,fire⟩
    rw [initial_redexes,List.mem_singleton] at mem
    subst a
    cases Option.some.inj (initial_step.symm.trans fire)
    have clr : LocalCutHistory.clear snapshot (LocalCutHistory.origins window) = true := by
      cases tail with
      | nil => exact next
      | cons => exact (Bool.and_eq_true_iff.mp next).1
    rw [clear_after] at clr
    contradiction

def exposure : ResidualInitialCut.Exposure (initial source) := ⟨window,cut,snapshot,snapshot⟩
theorem initial_read : ResidualInitialCut.read s0.net key (initial source) = some exposure := rfl

theorem local_report_fixed (reported : LocalCutHistory.reports source s0.net key ps table) :
    ps = [cut] ∧ table = LampingSourceTableReader.markings snapshot (window.rows source snapshot) := by
  obtain ⟨old,pre,s,e,found,checked,ran,read,path,value⟩ := reported
  cases Option.some.inj (actual_window.symm.trans found)
  obtain rfl := local_prefix_nil checked
  cases ran
  cases Option.some.inj (initial_read.symm.trans read)
  exact ⟨path,value⟩

theorem local_no_cross : ¬ PositiveReportSupport.OffDiagonal LocalCutHistory.reports source s0.net key := by
  rintro ⟨ps,table,reported,i,j,off,occupied⟩
  rw [(local_report_fixed reported).2] at occupied
  cases i <;> cases j
  · exact off rfl
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding (LampingSourceTableReader.markings snapshot (window.rows source snapshot)) false true) occupied
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding (LampingSourceTableReader.markings snapshot (window.rows source snapshot)) true false) occupied
  · exact off rfl
end S8S10.PortOrigin.NativeCommD0Local
