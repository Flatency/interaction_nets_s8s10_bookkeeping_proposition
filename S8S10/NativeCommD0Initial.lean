import S8S10.NativeCommD0Local
import S8S10.InputGraphSocketBindings

namespace S8S10.PortOrigin.NativeCommD0Initial
open NativeCommBodyFixture (key snapshot)
open NativeAnnLastWitness (source s0)
open NativeCommD0Local (window cut)

def exposure : LampingBinderCut.Exposure := ⟨window,cut,snapshot⟩
def rows := LampingSourceTableReader.markings snapshot (window.rows source snapshot)

theorem actual_exposure : InputGraphSocketBindings.exposure source s0.net key = some exposure := rfl

theorem input_rows (ct : source.Closed) :
    InputGraphSocketBindings.fromInput source (InputGraphBindingLookup.input source ct) exposure = rows := by
  rw [show InputGraphBindingLookup.input source ct = Source.binderAt source from funext (InputGraphBindingLookup.input_eq ct)]
  funext i j
  cases i <;> cases j <;> decide +kernel

theorem computed_fixed (reported : InputGraphSocketBindings.computed source s0.net key ps table) :
    ps = [cut] ∧ table = rows := by
  obtain ⟨ct,e,found,path,value⟩ := reported
  cases Option.some.inj (actual_exposure.symm.trans found)
  exact ⟨path,value.trans (input_rows ct)⟩

theorem computed_no_cross : ¬ PositiveReportSupport.OffDiagonal InputGraphSocketBindings.computed source s0.net key := by
  rintro ⟨ps,table,reported,i,j,off,occupied⟩
  rw [(computed_fixed reported).2] at occupied
  cases i <;> cases j
  · exact off rfl
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding rows false true) occupied
  · exact (by unfold BindingChoice.binding; decide +kernel : ¬ BindingChoice.binding rows true false) occupied
  · exact off rfl

theorem computed_diagonal : InputGraphSocketBindings.computed source s0.net key [cut] rows ∧
    BindingChoice.select rows = some true := by
  have ct : source.Closed := NativeAnnLastWitness.closed
  exact ⟨⟨ct,exposure,actual_exposure,rfl,(input_rows ct).symm⟩,by decide +kernel⟩
end S8S10.PortOrigin.NativeCommD0Initial
