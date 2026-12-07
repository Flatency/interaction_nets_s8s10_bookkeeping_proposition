import S8S10.FiniteNativeReplayCore
import S8S10.NativeCommReachableRoot

namespace S8S10.PortOrigin.NativeCommPublicTrace
open NativeCommReachableRoot
/-- A public trace supplies the native replay; the front gate remains explicit. -/
theorem root_equiv_last (closed : source.Closed)
    (report : Schedule.Trace (SourceTableSemantics.Fires R source) (fs ++ [f]) (refInit A source) u)
    (act : f.action = CommInstalledPorts.comm)
    (gate : ∀ o r, Schedule.Trace (RefFire o) fs (refInit A source) r →
      RefFire o r f u → FrontCompatible r f)
    (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    ∃ o r, Schedule.Trace (RefFire o) fs (refInit A source) r ∧ RefFire o r f u ∧
      (Reads r ctx term ↔ Reads u ctx term) :=
  root_equiv_fixed_last closed (FiniteNativeReplay.fixed report) act gate ctx
end S8S10.PortOrigin.NativeCommPublicTrace
