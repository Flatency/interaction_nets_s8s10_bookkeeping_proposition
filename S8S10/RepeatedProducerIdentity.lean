import S8S10.RepeatedAllScheduleContacts
import S8S10.GeneralLambdaSiblings

namespace S8S10.PortOrigin.RepeatedProducerIdentity

open SocketCausality (Tree atNode)
open RepeatedTrace (initial)
open RepeatedAllScheduleContacts (producer)
open GeneralLambdaSiblings (spread)
open Schedule (Steps)

def index (i : Fin 3) : Fin 6 := ⟨i.val + 3, by omega⟩

def parents (i : Fin 3) : Tree × Tree :=
  match (producer (index i)).1 with
  | .output _ _ x y => (x,y)
  | t => (t,t)

def wanted (i : Fin 3) : RepeatedRecognition.CopyKey :=
  if i = 0 then RepeatedIdentityPorts.key else RepeatedRecognition.callKey (i = 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sample : ∀ i : Fin 3,
    producer (index i) = (.output spread 2 (parents i).1 (parents i).2,
      .output spread 3 (parents i).1 (parents i).2) ∧
    GeneralLambdaSiblings.marks RepeatedMeetings.input (parents i).1 (parents i).2 = some (wanted i) := by
  decide +kernel

/-- Both fronts descend from one actual lambda spread in this history.
    Its positive syntax mark and negative binder mark identify the call. -/
theorem birth (i : Fin 3) (pre : Steps (RefStep o) k initial r)
    (_live : HistoryOracle.LiveFan r p n)
    (hit : RepeatedAllScheduleContacts.classify r p n = some (index i)) :
    RepeatedRecognition.birthKey r.past p n = some (wanted i) := by
  have key := RepeatedAllScheduleContacts.classify_iff.mp hit
  rw [(sample i).1] at key
  obtain ⟨pos,neg⟩ := ProducerBindingTransport.key_iff.mp key
  exact GeneralLambdaSiblings.repeatedKey pre pos neg (sample i).2

theorem locate (i : Fin 3) (pre : Steps (RefStep o) k initial r)
    (live : HistoryOracle.LiveFan r p n)
    (hit : RepeatedAllScheduleContacts.classify r p n = some (index i)) :
    HistoryOracle.locate r p n = some (RepeatedAllScheduleContacts.site (index i)) := by
  have h := birth i pre live hit
  apply (HistoryOracle.locate_iff pre).mpr
  obtain ⟨v,hv⟩ := i
  have options : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases options with rfl|rfl|rfl <;> exact ⟨⟨_,_,pre⟩,live,h⟩

/-- Ordered producer trees recover the public locator at the outer identity
    and either residual call, for every oracle and every native schedule. -/
theorem locate_of_trees (i : Fin 3) (pre : Steps (RefStep o) k initial r)
    (live : HistoryOracle.LiveFan r p n)
    (pos : atNode r p .dupPos = some (producer (index i)).1)
    (neg : atNode r n .dupNeg = some (producer (index i)).2) :
    HistoryOracle.locate r p n = some (RepeatedAllScheduleContacts.site (index i)) :=
  locate i pre live (RepeatedAllScheduleContacts.classify_iff.mpr (ProducerBindingTransport.key_iff.mpr ⟨pos,neg⟩))

end S8S10.PortOrigin.RepeatedProducerIdentity
