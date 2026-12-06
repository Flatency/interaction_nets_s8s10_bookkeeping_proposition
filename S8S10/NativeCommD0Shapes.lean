import S8S10.NativeCommD0Fixture
import S8S10.MultiOwnerBodyReturn
import S8S10.BinderSocketBirth
import S8S10.DynamicCopySockets
import S8S10.EagerBodyPins
import S8S10.LampingBinderCut

namespace S8S10.PortOrigin.NativeCommD0Shapes
open NativeCommBodyFixture (key)
open NativeAnnLastWitness (source s0)

theorem no_return : MultiOwnerBodyReturn.fromKey source s0.net key = none := rfl
theorem no_native : NativeBinderSocketRead.decode source s0.net key = none := rfl
theorem no_birth : BinderSocketBirth.decode source s0.net key = none := rfl
theorem no_copy (i : Bool) : DynamicCopySockets.pin s0.net key.1 i = none := rfl
theorem no_residual : GroupedResidualPins.decode s0.net key = none := rfl
theorem no_eager : EagerBodyPins.decode s0.net key = none := rfl

end S8S10.PortOrigin.NativeCommD0Shapes
