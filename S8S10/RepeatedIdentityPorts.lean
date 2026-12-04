import S8S10.RepeatedBinderPorts
import S8S10.LineagePortAnswer

namespace S8S10.PortOrigin.RepeatedIdentityPorts
open RepeatedRecognition (CopyKey birthKey)
open RepeatedSource (inputI siteF)
open RepeatedEveryPrefix (sourceInput)

/-- Original I in the actual received by f, before calls are distributed. -/
def key : CopyKey := ⟨⟨inputI, []⟩, RepeatedBinderPorts.fBinder⟩
def slots : Branches Source.Addr := ⟨siteF false, siteF true⟩

theorem input_hits : birthKey RepeatedTrace.canonical.past 32 33 = some key ∧
    birthKey RepeatedTrace.alternate.past 28 29 = some key := by decide +kernel

private theorem order : RepeatedEveryPrefix.OrderedKey key slots := by
  intro past k l q hit req binder
  have h : (Lineage.history { RepeatedMeetings.input with rows := [] } past).lookup k = some l := by
    simpa only [Lineage.history_change_rows] using hit
  exact RepeatedBinderPorts.f_uses h req binder

theorem ports (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (hit : birthKey r.past p n = some key) (b : Bool) :
    Lineage.atPort sourceInput ⟨r⟩ p b = some (key.port slots .binder b) ∧
    Lineage.atPort sourceInput ⟨r⟩ n b = some (key.port slots .body b) := by
  change Lineage.atPort { RepeatedMeetings.input with rows := [] } _ _ _ = _ ∧
    Lineage.atPort { RepeatedMeetings.input with rows := [] } _ _ _ = _
  simpa only [Lineage.atPort_change_rows] using RepeatedEveryPrefix.key_ports pre order hit b

theorem old_answer (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (hit : birthKey r.past p n = some key) : Lineage.answer RepeatedMeetings.input r p n = some true := by
  have same := Lineage.answer_eq_of_ports
    (RepeatedEveryPrefix.key_ports pre order hit)
    (RepeatedEveryPrefix.key_ports (RepeatedTrace.canonical_reachable o) order input_hits.1)
  exact same.trans (by decide +kernel)

end S8S10.PortOrigin.RepeatedIdentityPorts
